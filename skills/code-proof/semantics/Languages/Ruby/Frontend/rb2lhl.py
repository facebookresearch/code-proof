from __future__ import annotations
import argparse,json,re,subprocess,sys,tempfile
from pathlib import Path
from typing import Any
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parents[2]))
from Languages.Ruby.pin import load_pin,ruby_executable,runtime_identity
_,PIN=load_pin()

SUPPORTED_NODES = {
    "Program": "structural", "Statements": "structural", "Def": "pattern",
    "Parameters": "pattern", "RequiredParameter": "pattern", "Arguments": "structural",
    "Integer": "modelled", "True": "modelled", "False": "modelled", "Nil": "modelled",
    "LocalVariableRead": "modelled", "LocalVariableWrite": "modelled", "Call": "pattern",
    "If": "modelled", "Else": "structural", "Return": "modelled", "Parentheses": "structural",
}

class Rejection(Exception):
 def __init__(self,code,node,detail):
  loc=(node or {}).get("location",{}); self.code=code; self.line=loc.get("line",1); self.column=loc.get("column",0); self.detail=detail
def f(n,k,d=None): return (n or {}).get("fields",{}).get(k,d)
def fail(n,c,d): raise Rejection(c,n,d)
def prism(path):
 runtime_identity()
 with tempfile.TemporaryDirectory(prefix="ruby-prism-") as t:
  p=Path(t)/"source.rb"; p.write_bytes(path.read_bytes())
  r=subprocess.run([ruby_executable(),*PIN["flags"],"-rjson","-rprism",str(HERE/"parse.rb"),str(p)],capture_output=True,text=True,timeout=10,env=PIN["env"],encoding="utf-8",errors="strict")
 if r.returncode: raise RuntimeError(r.stderr.strip() or "pinned Prism parser failed")
 try: o=json.loads(r.stdout)
 except json.JSONDecodeError as e: raise RuntimeError("Prism parser returned invalid JSON") from e
 expected={"engine":"ruby","version":str(PIN["version"]),"revision":str(PIN["revision"]),"platform":str(PIN["platform"]),"prism":str(PIN["prism"])}
 if {k:o.get(k) for k in expected}!=expected: raise RuntimeError("Prism runtime pin mismatch")
 if not o["success"]:
  e=(o.get("errors") or [{}])[0]; fail({"location":{"line":e.get("line",1),"column":e.get("column",0)}},"RB_SYNTAX",e.get("message","invalid syntax"))
 return o["ast"]
def cp(e): return {k:set(v) for k,v in e.items()}
def join(a,b): return {k:a[k]|b[k] for k in a}
def validate_tree(node):
 if isinstance(node,dict):
  kind=node.get("kind")
  if kind is not None and kind not in SUPPORTED_NODES: fail(node,"RB_UNSUPPORTED",f"unsupported Prism node {kind}")
  for value in node.values(): validate_tree(value)
 elif isinstance(node,list):
  for value in node: validate_tree(value)

class Translator:
 def __init__(self,ast):
  validate_tree(ast)
  self.ast=ast; self.funcs={}; self.params={}; self.slots={}
  for n in f(f(ast,"statements"),"body",[]):
   if n.get("kind")!="Def": fail(n,"RB_TOPLEVEL","only method definitions are allowed")
   name=f(n,"name")
   if not isinstance(name,str) or not re.fullmatch(r"[a-z_][A-Za-z0-9_]*",name) or name=="program": fail(n,"RB_NAME","method name is invalid or reserved by the generated module")
   if f(n,"receiver") is not None: fail(n,"RB_DEF_TARGET","singleton methods are not supported")
   if name in self.funcs: fail(n,"RB_DUP_DEF","duplicate method definition")
   self.funcs[name]=n
  if not self.funcs: fail(ast,"RB_EMPTY","at least one method definition is required")
  self.func_symbols={name:f"rubyFunc{index}" for index,name in enumerate(self.funcs)}
  graph={name:[] for name in self.funcs}
  def scan(node, owner):
   if isinstance(node,dict):
    if node.get("kind")=="Call" and f(node,"receiver") is None and f(node,"name") in self.funcs: graph[owner].append((f(node,"name"),node))
    for value in node.values(): scan(value,owner)
   elif isinstance(node,list):
    for value in node: scan(value,owner)
  for name,node in self.funcs.items(): scan(node,name)
  state={name:0 for name in self.funcs}
  def visit(name):
   state[name]=1
   for target,node in graph[name]:
    if state[target]==1: fail(node,"RB_RECURSION","recursive methods are not supported")
    if state[target]==0: visit(target)
   state[name]=2
  for name in self.funcs:
   if state[name]==0: visit(name)
  for name,n in self.funcs.items():
   p=f(n,"parameters"); ps=[f(x,"name") for x in f(p,"requireds",[])]
   if any(f(p,k) for k in ("optionals","rest","posts","keywords","keyword_rest","block")): fail(p,"RB_ARGS","only required positional parameters are supported")
   ls=f(n,"locals",[])
   if len(set(ps))!=len(ps) or len(set(ls))!=len(ls): fail(n,"RB_LOCAL","duplicate local variable or parameter")
   if any(x not in ls for x in ps): fail(n,"RB_ARGS","parameter is missing from local variable table")
   self.params[name]=ps; self.slots[name]={x:i for i,x in enumerate(ls)}
 def expr(self,n,name,env):
  k=n.get("kind")
  if k=="Integer": return ".int ("+str(f(n,"value"))+")",{"Int"}
  if k=="True": return ".bool true",{"True"}
  if k=="False": return ".bool false",{"False"}
  if k=="Nil": return ".nil",{"Nil"}
  if k=="LocalVariableRead":
   slot=self.slots[name].get(f(n,"name"))
   if slot is None: fail(n,"RB_NAME","unknown local variable")
   return f".local {slot}",set(env[slot])
  if k=="Parentheses":
   b=f(n,"body"); xs=f(b,"body",[]) if b and b.get("kind")=="Statements" else [b]
   if len(xs)!=1 or xs[0] is None: fail(n,"RB_PARENS","parentheses must contain exactly one expression")
   return self.expr(xs[0],name,env)
  if k=="Call":
   recv=f(n,"receiver"); op=f(n,"name"); an=f(n,"arguments"); args=f(an,"arguments",[]) if an else []
   if f(n,"call_operator_loc") is not None: fail(n,"RB_OPERATOR","operator calls with an explicit receiver are not supported")
   if recv is None:
    if op not in self.funcs: fail(n,"RB_CALL","only calls to defined methods are supported")
    if len(args)!=len(self.params[op]): fail(n,"RB_ARITY","wrong number of arguments in method call")
    vals=[]
    for x in args:
     code,tags=self.expr(x,name,env)
     if tags!={"Int"}: fail(x,"RB_CALL_ARG","method arguments must be integers")
     vals.append(code)
    return f".call {json.dumps(op)} [{', '.join(vals)}]", {"Int"}
   if op in {"-@","+@"} and not args:
    value,tags=self.expr(recv,name,env)
    if tags!={"Int"}: fail(n,"RB_INT","unary sign operator requires an integer operand")
    return (f".sub (.int 0) ({value})" if op=="-@" else value),{"Int"}
   if len(args)!=1: fail(n,"RB_OPERATOR","binary operator requires one right operand")
   left,lt=self.expr(recv,name,env); right,rt=self.expr(args[0],name,env)
   ops={"+":("add","Int"),"-":("sub","Int"),"<":("lt","Bool"),"==":("eq","Bool")}
   if op not in ops: fail(n,"RB_OPERATOR","unsupported operator")
   fun,typ=ops[op]
   if op in {"+","-","<"} and (lt!={"Int"} or rt!={"Int"}): fail(n,"RB_INT","operator operands must be integers on every path")
   return f".{fun} ({left}) ({right})",({"Int"} if typ=="Int" else {"True","False"})
  fail(n,"RB_EXPR",f"unsupported expression node {k}")
 def stmt(self,n,name,env,tail=False):
  if n is None:
   if tail: fail(None,"RB_RETURN_TYPE","methods must return integers")
   return ".skip",env
  k=n.get("kind")
  if k=="Statements":
   xs=f(n,"body",[])
   if not xs:
    if tail: fail(n,"RB_RETURN_TYPE","methods must return integers")
    return ".skip",env
   codes=[]; cur=env
   for i,x in enumerate(xs):
    c,cur=self.stmt(x,name,cur,tail and i==len(xs)-1); codes.append(c)
   return (codes[0] if len(codes)==1 else f".seq [{', '.join(codes)}]"),cur
  if k=="Return":
   a=f(n,"arguments"); xs=f(a,"arguments",[]) if a else []
   if len(xs)>1: fail(n,"RB_RETURN","return accepts at most one value")
   value,tags=self.expr(xs[0],name,env) if xs else (".nil",{"Nil"})
   if tags!={"Int"}: fail(n,"RB_RETURN_TYPE","methods must return integers")
   return f".ret ({value})",env
  if k=="LocalVariableWrite":
   slot=self.slots[name].get(f(n,"name"))
   if slot is None: fail(n,"RB_NAME","unknown local variable")
   value,tags=self.expr(f(n,"value"),name,env); out=cp(env); out[slot]=tags; code=f".assign {slot} ({value})"
   if tail and tags!={"Int"}: fail(n,"RB_RETURN_TYPE","methods must return integers")
   return (f".seq [{code}, .ret (.local {slot})]" if tail else code),out
  if k=="If":
   pred=self.expr(f(n,"predicate"),name,env)[0]; yes,ye=self.stmt(f(n,"statements"),name,cp(env),tail); alt=f(n,"subsequent")
   if alt is None:
    if tail: fail(n,"RB_RETURN_TYPE","if expression used as a method result requires an else branch")
    no,ne=".skip",cp(env)
   elif alt.get("kind")=="Else": no,ne=self.stmt(f(alt,"statements"),name,cp(env),tail)
   elif alt.get("kind")=="If": no,ne=self.stmt(alt,name,cp(env),tail)
   else: fail(alt,"RB_ELSE","unsupported conditional branch")
   return f".ite ({pred}) ({yes}) ({no})",join(ye,ne)
  if k in {"Call","Integer","True","False","Nil","LocalVariableRead","Parentheses"}:
   val,tags=self.expr(n,name,env)
   if tail and tags!={"Int"}: fail(n,"RB_RETURN_TYPE","methods must return integers")
   return (f".ret ({val})" if tail else ".skip"),env
  fail(n,"RB_STMT",f"unsupported statement node {k}")
 def compile(self):
  out=[]
  for name,n in self.funcs.items():
   ls=f(n,"locals",[]); ps=[self.slots[name][x] for x in self.params[name]]
   initial={i:({"Int"} if i in ps else {"Nil"}) for i in range(len(ls))}
   body,_=self.stmt(f(n,"body"),name,initial,True)
   params=", ".join(map(str,ps))
   out.append(f"def {self.func_symbols[name]} : Ruby.Func := {{ name := {json.dumps(name)}, params := [{params}], body := {body} }}")
  symbols=", ".join(self.func_symbols.values())
  return "\n".join(["open Ruby",*out,f"def program : Ruby.Program := {{ funcs := [{symbols}] }}"])
def main(argv=None):
 p=argparse.ArgumentParser(); p.add_argument("--src",required=True,type=Path); p.add_argument("--module",required=True); p.add_argument("--func"); a=p.parse_args(argv)
 if not re.fullmatch(r"[A-Z][A-Za-z0-9_]*",a.module): print("REJECT RB_MODULE line=1 column=0 invalid module name",file=sys.stderr); return 3
 try:
  t=Translator(prism(a.src))
  if a.func is not None and a.func not in t.funcs: fail(t.ast,"RB_FUNC","selected method is not defined")
  out=t.compile()
  if a.func is not None:
   symbols=", ".join(t.func_symbols.values())
   out=out.replace(f"funcs := [{symbols}]",f"funcs := [{t.func_symbols[a.func]}]")
  print(f"namespace {a.module}\n{out}\nend {a.module}"); return 0
 except Rejection as e: print(f"REJECT {e.code} line={e.line} column={e.column} {e.detail}",file=sys.stderr); return 3
 except Exception as e: print(f"FRONTEND_ERROR {type(e).__name__}: {e}",file=sys.stderr); return 2
if __name__=="__main__": raise SystemExit(main())
