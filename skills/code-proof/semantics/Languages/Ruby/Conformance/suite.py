from __future__ import annotations
import argparse,json,os,re,subprocess,sys,tempfile
from pathlib import Path
SEM=Path(os.environ.get("LEANSEM_SEMANTICS",Path.cwd())).resolve()
sys.path.insert(0,str(SEM/"Languages"/"Ruby"))
sys.path.insert(0,str(SEM/"tools"))
from pin import load_pin,ruby_executable,runtime_identity
import langdriver
_,PIN=load_pin()
CORPORA_ROOT=Path(os.environ.get("LEANSEM_CORPORA",str(SEM/"corpora"/"fetched"))).resolve()
SOURCE=Path(os.environ.get("LEANSEM_RUBY_SOURCE",str(CORPORA_ROOT/"ruby"))).resolve()
SUITES=(
 ("integer","test/ruby/test_fixnum.rb",(("test_plus",9,9),("test_sub",7,7))),
 ("control","test/ruby/test_assignment.rb",(("test_return",63,1),)),
)
INT=re.compile(r"^[\s0-9a-fA-FxX_()+\-]+$")
ATOM=re.compile(r"^[+-]?(?:0[xX][0-9a-fA-F_]+|[0-9][0-9_]*)$")
DEF=re.compile(r"^(?P<indent> *)def\s+(?P<name>[A-Za-z_][A-Za-z0-9_!?]*)")
RETURN=re.compile(r"def r;\s*return(?:\s+([^;]+))?;\s*end;\s*a\s*=\s*r\(\);\s*assert_equal\(([^,]+),\s*a\)")
SUMMARY=re.compile(r"(\d+)\s+tests?,\s*(\d+)\s+assertions?,\s*(\d+)\s+failures?,\s*(\d+)\s+errors?",re.I)
FETCH_COMMAND="ci/fetch-corpora.py ruby"
def integer(text):
 text=text.strip()
 if not ATOM.fullmatch(text): return None
 sign=-1 if text.startswith("-") else 1
 digits=text.lstrip("+-").replace("_","")
 return sign*(int(digits,16) if digits.lower().startswith("0x") else int(digits))
def split_args(text):
 result=[]; start=0; stack=[]; quote=None; escaped=False; pairs={")":"(","]":"[","}":"{"}
 for index,char in enumerate(text):
  if quote:
   if escaped: escaped=False
   elif char=="\\": escaped=True
   elif char==quote: quote=None
  elif char in "'\"": quote=char
  elif char in "([{": stack.append(char)
  elif char in ")]}":
   if not stack or stack[-1]!=pairs[char]: return []
   stack.pop()
  elif char=="," and not stack:
   result.append(text[start:index].strip()); start=index+1
 result.append(text[start:].strip())
 return result
def calls(text):
 results=[]; cursor=0
 while True:
  at=text.find("assert_equal(",cursor)
  if at<0: return results
  start=at+len("assert_equal("); depth=1; quote=None; escaped=False; index=start
  while index<len(text) and depth:
   char=text[index]
   if quote:
    if escaped: escaped=False
    elif char=="\\": escaped=True
    elif char==quote: quote=None
   elif char in "'\"": quote=char
   elif char=="(": depth+=1
   elif char==")": depth-=1
   index+=1
  if depth: return results
  results.append(split_args(text[start:index-1])); cursor=index
def extract(path,domain,methods):
 active=None; active_indent=None; output=[]; hits={name:0 for name in methods}
 for line_no,line in enumerate(path.read_text(encoding="utf-8").splitlines(),1):
  definition=DEF.match(line)
  if definition:
   indent=len(definition.group("indent")); name=definition.group("name")
   if name in hits:
    active=name; active_indent=indent
   elif active is not None and active_indent is not None and indent<=active_indent:
    active=None; active_indent=None
  if active not in hits: continue
  if domain=="control":
   for found in RETURN.finditer(line):
    expression=(found.group(1) or "nil").strip()
    expected=integer(found.group(2))
    if expected is not None and INT.fullmatch(expression): output.append((active,expression,line_no)); hits[active]+=1
   continue
  for args in calls(line):
   if len(args)<2 or integer(args[0]) is None or not INT.fullmatch(args[1]): continue
   output.append((active,args[1],line_no)); hits[active]+=1
 return output,hits
def run_tests(path,methods):
 pattern=r"/\A(?:"+"|".join(methods)+r")\z/"
 env=dict(PIN["env"])
 return subprocess.run([ruby_executable(),"-Itest",str(path),"--name",pattern],cwd=SOURCE,env=env,capture_output=True,text=True,timeout=180)
def parse_summary(text):
 matches=SUMMARY.findall(text)
 if len(matches)!=1: return None
 return tuple(int(value) for value in matches[0])
def summary_matches(summary,expected_tests,expected_assertions):
 if summary is None: return False
 tests,assertions,failures,errors=summary
 return tests==expected_tests and assertions==expected_assertions and failures==0 and errors==0
def output_tail(text):
 if isinstance(text,bytes): text=text.decode("utf-8",errors="replace")
 return (text or "").splitlines()[-20:]
def diagnostic(reason,**fields):
 print(json.dumps({"layer":"ruby-ruby-diag","verdict":"error","reason":reason,**fields},sort_keys=True),flush=True)
def main():
 parser=argparse.ArgumentParser()
 parser.add_argument("--run-oracle",action="store_true")
 parser.add_argument("--jobs",type=int,default=1)
 args=parser.parse_args()
 if not args.run_oracle: return 2
 if not SOURCE.is_dir():
  diagnostic("missing_corpus",source_path=str(SOURCE),fetch_command=FETCH_COMMAND)
  return 2
 for _,relative,_ in SUITES:
  path=SOURCE/relative
  if not path.is_file():
   diagnostic("missing_manifest_file",source_path=str(path),fetch_command=FETCH_COMMAND)
   return 2
 runtime_identity()
 candidates=[]; official=[]
 for domain,relative,specs in SUITES:
  path=SOURCE/relative
  methods=tuple(spec[0] for spec in specs)
  expected_assertions=sum(spec[1] for spec in specs)
  try:
   result=run_tests(relative,methods)
  except subprocess.TimeoutExpired as error:
   diagnostic("runner_nonzero",source_path=str(path),methods=list(methods),exit_code=None,stdout_tail=output_tail(error.stdout),stderr_tail=output_tail(error.stderr))
   return 3
  combined=(result.stdout or "")+"\n"+(result.stderr or "")
  if result.returncode:
   diagnostic("runner_nonzero",source_path=str(path),methods=list(methods),exit_code=result.returncode,stdout_tail=output_tail(result.stdout),stderr_tail=output_tail(result.stderr))
   return 3
  summary=parse_summary(combined)
  if summary is None:
   diagnostic("missing_summary",source_path=str(path),methods=list(methods),exit_code=result.returncode,stdout_tail=output_tail(result.stdout),stderr_tail=output_tail(result.stderr))
   return 4
  tests,assertions,failures,errors=summary
  if not summary_matches(summary,len(methods),expected_assertions):
   diagnostic("run_count_mismatch",source_path=str(path),methods=list(methods),expected_tests=len(methods),actual_tests=tests,expected_assertions=expected_assertions,actual_assertions=assertions,stdout_tail=output_tail(result.stdout),stderr_tail=output_tail(result.stderr))
   return 4
  rows,hits=extract(path,domain,methods)
  for method,_,expected_candidates in specs:
   if hits[method]!=expected_candidates:
    diagnostic("candidate_count_mismatch",source_path=str(path),method=method,expected_candidates=expected_candidates,actual_candidates=hits[method])
    return 4
  candidates.extend((domain,relative,*row) for row in rows)
  official.append({"source":relative,"methods":list(methods),"status":"passed","tests":tests,"assertions":assertions,"accepted":len(rows)})
 with tempfile.TemporaryDirectory(prefix="ruby-suite-") as temp:
  paths=[]
  for domain,relative,method,expression,line in candidates:
   index=len(paths); name=f"suite_{domain}_{index:04d}"
   program=Path(temp)/f"{name}.rb"
   program.write_text(f"# lhl-case: {name} []\ndef {name}\n  {expression}\nend\n",encoding="utf-8")
   paths.append(str(program))
  verdicts=langdriver.run_programs(paths,"Ruby",max(1,args.jobs))
  for row in verdicts: print(json.dumps(row,sort_keys=True),flush=True)
 if len(verdicts)!=len(paths):
  diagnostic("candidate_count_mismatch",expected_candidates=len(paths),actual_candidates=len(verdicts))
  return 5
 if any(row.get("verdict")!="agree" for row in verdicts): return 5
 print(json.dumps({"layer":"ruby-ruby","oracle":runtime_identity(),"official":official,"candidates":len(candidates),"verdict":"agree"},sort_keys=True))
 return 0
if __name__=="__main__": raise SystemExit(main())
