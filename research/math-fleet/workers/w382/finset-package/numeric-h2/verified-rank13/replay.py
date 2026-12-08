"""Extract the exact physical rank-13 component. Pass --lean to compile it."""
import argparse
import hashlib
import os
from pathlib import Path
import subprocess

parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument("candidate",type=Path)
parser.add_argument("out",type=Path)
parser.add_argument("--lean",type=Path)
parser.add_argument("--memory",type=int,default=2500,help="Maximum Lean memory in MB")
args=parser.parse_args()
data=args.candidate.read_bytes()
assert hashlib.sha256(data).hexdigest()=="b23ff43628097b092414a407ad94657d9b9b17dd588ad442461a461b465f0dc9"
lines=data.decode().splitlines(keepends=True)
def find(prefix,start=0):
    return next(i for i in range(start,len(lines)) if lines[i].startswith(prefix))
def section(a,b):return "".join(lines[a:b])
main=lines.index("namespace OMA.Erdos142P22\n")
stop=lines.index("end FourTermInterval.AvailabilityCatalogue\n")+1
implicit=lines.index("namespace Erdos142Interval90.ImplicitTwelve\n")
layout=find("def layout ",implicit)
physical="import Std\nnoncomputable section\n"+section(main,stop)+section(implicit,layout)+"\nend Erdos142Interval90.ImplicitTwelve\nend OMA.Erdos142P22\n"
truth=lines.index("namespace Erdos142Interval90.TruthColumns\n")
first=lines.index("namespace Erdos142Interval90.TailDictionary\n")
second=lines.index("namespace Erdos142Interval90.TailDictionary\n",first+1)
geometry="import Patched\nnoncomputable section\nnamespace OMA.Erdos142P22\n"+section(truth,second)+"\nend OMA.Erdos142P22\n"
dag=find("private def rank13Node")
end=find("def entry ",dag)
body=("import H2Geometry\nnoncomputable section\nnamespace OMA.Erdos142P22\nnamespace Erdos142Interval90.TailDictionary\n"+
      "open Erdos142Interval90.TruthColumns\n"+section(dag,end)+
      "\nset_option maxRecDepth 65536 in\nset_option maxHeartbeats 0 in\n"+
      "theorem physical13_direct : rank13Entry.truth = validMasks 23 13 := by decide +kernel\n"+
      "#print axioms physical13_direct\nend Erdos142Interval90.TailDictionary\nend OMA.Erdos142P22\n")
args.out.mkdir(exist_ok=True,parents=True)
modules={"Patched":physical,"H2Geometry":geometry,"Dense13":body}
for name,source in modules.items():
    (args.out/(name+".lean")).write_text(source)
if args.lean:
    lean=args.lean.resolve()
    assert "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in subprocess.check_output([lean,"--version"],text=True)
    for name in modules:
        print(name,flush=True)
        subprocess.run([lean,"-j1","-DwarningAsError=true",f"-M{args.memory}","-o",name+".olean",name+".lean"],
                       check=True,cwd=args.out,env=dict(os.environ,LEAN_PATH=str(args.out.resolve())),timeout=1200)
