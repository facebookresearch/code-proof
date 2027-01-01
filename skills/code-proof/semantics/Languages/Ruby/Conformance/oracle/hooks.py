from __future__ import annotations
import hashlib,json,os,re,subprocess,sys,tempfile
from pathlib import Path
HERE=Path(__file__).resolve().parent
LANG=HERE.parents[1]
SEMANTICS=HERE.parents[3]
sys.path.insert(0,str(SEMANTICS))
from Languages.Ruby.pin import load_pin,ruby_executable,runtime_identity
_,PIN=load_pin()
COMMENT="#"
EXT=".rb"
ORACLE_NAME="CRuby"
FRONTEND="Languages/Ruby/Frontend/rb2lhl.py"
UNIT_TARGETS=["RubyTests","Harness.Ruby"]
BUILD_TARGETS=["Ruby","Harness.Ruby"]
COPY=["Core","Proofs","Languages","tools","lakefile.toml","lake-manifest.json","lean-toolchain","Core.lean","Proofs.lean"]
MUTANT_LEAN_TIMEOUT=60
GEN_DEV=[(1, 15), (10, 15)]
FUEL=100000
def hashes(paths):
 return [(p.name,hashlib.sha256(p.read_bytes()).hexdigest()) for p in paths]
def oracle_identity():
 actual=runtime_identity()
 return [actual,hashes([LANG/"oracle.toml",LANG/"pin.py",HERE/"hooks.py"])]
def frontend_identity(frontend):
 fe=Path(frontend).resolve().parent
 return hashes([fe/"parse.rb",fe/"rb2lhl.py",LANG/"pin.py",LANG/"oracle.toml"])+[runtime_identity()]
def translate(path,frontend):
 r=subprocess.run([sys.executable,frontend,"--src",path,"--module","T"],capture_output=True,text=True,timeout=30)
 return {"rc":r.returncode,"stdout":r.stdout,"stderr":r.stderr}
def render(value):
 if value is None: return "OK None"
 if value is True: return "OK True"
 if value is False: return "OK False"
 if isinstance(value,int) and not isinstance(value,bool): return f"OK {value}"
 return "EXC TypeError"
def run_one(path,func,args):
 _,pin=load_pin()
 script=Path(path).read_text(encoding="utf-8")
 driver="""
require "json"
args = JSON.parse(ARGV.fetch(0))
name = ARGV.fetch(1)
value = BasicObject.instance_method(:__send__).bind(Object.allocate).call(name, *args)
case value
when Integer
  STDOUT.write("OK #{value}\\n")
when TrueClass
  STDOUT.write("OK True\\n")
when FalseClass
  STDOUT.write("OK False\\n")
when NilClass
  STDOUT.write("OK None\\n")
else
  STDOUT.write("EXC TypeError\\n")
end
"""
 with tempfile.TemporaryDirectory(prefix="ruby-oracle-") as tmp:
  program=Path(tmp)/"program.rb"
  program.write_text(script+"\n"+driver,encoding="utf-8")
  try:
   r=subprocess.run([ruby_executable(),*pin["flags"],"-rjson",str(program),json.dumps(args,separators=(",",":")),func],capture_output=True,text=True,timeout=5,env=pin["env"],encoding="utf-8",errors="replace")
  except subprocess.TimeoutExpired:
   return "TIMEOUT"
 if r.returncode!=0:
  match=re.search(r"([A-Z]\w*(?:::[A-Z]\w*)*)",r.stderr)
  return "EXC "+(match.group(1) if match else "RuntimeError")
 rows=r.stdout.splitlines()
 if len(rows)!=1 or not (rows[0].startswith("OK ") or rows[0].startswith("EXC ")):
  raise RuntimeError("Ruby oracle returned malformed output")
 return rows[0]
def run_oracle(path,cases):
 return [run_one(path,func,args) for func,args in cases]
def lean_val(value):
 if isinstance(value,bool): return f"({'.bool true' if value else '.bool false'})"
 if isinstance(value,int): return f"({value})"
 raise ValueError("Ruby cases accept integer arguments only")
def lean_prepare(translation):
 return "import Ruby.Semantics.Run\nimport Harness.Ruby\n"+translation
def lean_case(func,args):
 if not re.fullmatch(r"[a-z_][A-Za-z0-9_]*",func): raise ValueError("invalid method name")
 vals=", ".join(lean_val(x) for x in args)
 return f'#eval IO.println (Harness.Ruby.outcome (Ruby.run T.program {FUEL} "{func}" [{vals}]))'
def undecided(oracle,lean):
 return lean=="FUEL" and oracle=="TIMEOUT"
def smoke_case():
 source="def add(x, y)\n  x + y\nend\n"
 return source,[("add",[2,3])],"OK 5"
def oracle_description():
 p=runtime_identity()
 return f'CRuby {p["version"]} {p["revision"]} Prism {p["prism"]} {p["platform"]}'
BUILD_TARGETS=["Ruby","Harness.Ruby"]
COPY=["Core","Proofs","Languages","tools","lakefile.toml","lake-manifest.json","lean-toolchain","Core.lean","Proofs.lean"]
MUTANT_LEAN_TIMEOUT=60
COPY=["Core","Proofs","Languages","tools","lakefile.toml","lake-manifest.json",
      "lean-toolchain","Core.lean","Proofs.lean"]
MUTANT_LEAN_TIMEOUT=60
