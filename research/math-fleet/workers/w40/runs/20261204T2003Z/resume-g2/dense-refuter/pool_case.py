"""Materialize validated geometric row masks in Lean and check a reflected cell."""
import argparse
from pathlib import Path
from hashlib import sha256
import json,os,shutil,subprocess,time
parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument("groups",type=Path);parser.add_argument("index",type=int);parser.add_argument("out",type=Path)
parser.add_argument("lean",type=Path);parser.add_argument("receipt",type=Path)
args=parser.parse_args();i=args.index;out=args.out.resolve();out.mkdir(exist_ok=True,parents=True)
ids=list(map(int,args.groups.read_text().splitlines()[i].split()))
def write(n,t):
    (out/(n+'.lean')).write_text(t)
pages=[]
for k in range(0,len(ids),96):
    mod=f'Ranked{i}Page{k//96:03}';symbol=f'part{i}_{k//96}';rows=','.join(map(str,ids[k:k+96]))
    write(mod,'import RankedPool\nnamespace W40RankedPool\nset_option maxRecDepth 100000 in\nset_option maxHeartbeats 50000000 in\n'+f'def {symbol} : Pool := by\n  refine certify [{rows}] ?value ?check\n  case check => conv => lhs; reduce\nend W40RankedPool\n')
    pages.append((mod,symbol))
root=f'Ranked{i}Root';facts=[p[1] for p in pages]
write(root,''.join(f'import {name}\n' for name,_ in pages)+'''namespace W40RankedPool
open W40PairData W40FullPairs W40Reflection W40Rules W40Coloring
'''+f'def gathered := together [{",".join(facts)}]\n'+f'def e := W40FullPairs.record {i}\n'+'''def proof? := W40FullPairs.parse ((e>>>24).log2+1) (e>>>24)
def verified := match proof? with
  | some (t,1) => checked gathered (cube (left e)) (cube (right e)) t
  | _ => false
theorem toTarget (ok : verified = true) {h : Coloring}
    (a : Holds h (cube (left e))) (b : Holds (mirror h) (cube (right e))) : Target h := by
  unfold verified at ok
  split at ok
  next t _ => exact target gathered ok a b
  next => contradiction
end W40RankedPool
#print axioms W40RankedPool.toTarget
''')
leaf=f'Ranked{i}Closed'
write(leaf,'import '+root+'\nnamespace W40RankedPool\nopen W40PairData W40FullPairs W40Reflection W40Rules W40Coloring\nset_option maxRecDepth 100000 in\nset_option maxHeartbeats 50000000 in\ntheorem verifiedCell : verified = true := by decide +kernel\ntheorem complete {h : Coloring} (a : Holds h (cube (left e))) (b : Holds (mirror h) (cube (right e))) : Target h := toTarget verifiedCell a b\nend W40RankedPool\n#print axioms W40RankedPool.complete\n')
mods=[n for n,_ in pages]+[root,leaf];rs=[]
for m in mods:
    src=out/(m+'.lean');cmd=[str(args.lean.resolve()),'-j1','-DElab.async=false','-s','131072','-o',m+'.olean',src.name]
    env=dict(os.environ,LEAN_PATH=str(out)+':'+os.environ['LEAN_PATH']);begin=time.monotonic()
    run=subprocess.run(cmd,cwd=out,env=env,capture_output=True,text=True)
    ok=not run.returncode and 'warning:' not in run.stdout and 'sorryAx' not in run.stdout
    sha=lambda q:sha256(q.read_bytes()).hexdigest()
    rs.append(dict(module=m,command=cmd,exit_code=run.returncode,clean=ok,seconds=round(time.monotonic()-begin,3),source_sha256=sha(src),stdout=run.stdout,stderr=run.stderr,olean_sha256=sha(out/(m+'.olean')) if ok else None))
    (out/(m+'.json')).write_text(json.dumps(rs[-1],indent=2)+'\n')
    if not ok:break
complete=all(x['clean'] for x in rs) and len(rs)==len(mods)
args.receipt.write_text(json.dumps(dict(complete=complete,cell=i,clauses=len(ids),kernel=subprocess.check_output([args.lean,'--version'],text=True).strip(),groups_sha256=sha(args.groups),checks=rs),indent=2)+'\n')
print(rs[-1]['module'],rs[-1]['exit_code'],rs[-1]['stdout'][:500],flush=True)
raise SystemExit(0 if complete else 1)
