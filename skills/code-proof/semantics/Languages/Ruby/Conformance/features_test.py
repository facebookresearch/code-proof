from __future__ import annotations
import re,subprocess,sys
from pathlib import Path
HERE=Path(__file__).resolve().parent
LANG=HERE.parent
FE=LANG/"Frontend"
sys.path.insert(0,str(FE))
import rb2lhl
_,pin=rb2lhl.load_pin()
proc=subprocess.run([rb2lhl.ruby_executable(),*pin["flags"],"-rprism","-e",'puts Prism::Node.subclasses.map { |c| c.name.delete_prefix("Prism::").delete_suffix("Node") }.sort'],capture_output=True,text=True,timeout=10,env=pin["env"])
if proc.returncode: raise SystemExit(1)
kinds=set(proc.stdout.splitlines())
text=(FE/"FEATURES.md").read_text(encoding="utf-8")
rows={}
for line in text.splitlines():
 if not line.startswith("| "): continue
 cells=[x.strip() for x in line.split("|")]
 if len(cells)<4 or cells[2] not in {"modelled","structural","pattern","rejected"}: continue
 rows[cells[1].strip(chr(96))]=cells[2]
if set(rows)!=kinds: raise SystemExit(1)
if {name:verdict for name,verdict in rows.items() if verdict!="rejected"}!=rb2lhl.SUPPORTED_NODES: raise SystemExit(1)
for path in sorted((HERE/"reject").glob("*.rb")):
 source=path.read_text(encoding="utf-8")
 match=re.search(r"^# expect-reject: ([A-Z0-9_]+)$",source,re.M)
 if not match: raise SystemExit(1)
 result=subprocess.run([sys.executable,str(FE/"rb2lhl.py"),"--src",str(path),"--module","RejectCheck"],capture_output=True,text=True,timeout=30)
 if result.returncode!=3 or match.group(1) not in result.stderr: raise SystemExit(1)
