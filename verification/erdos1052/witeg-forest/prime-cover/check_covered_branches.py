"""Match every internal node to its checked (L, tags, ratio) floor block, then certify every child."""
from pathlib import Path
from hashlib import sha256
import json, subprocess, time
ROOT=Path(__file__).resolve().parent
row=json.loads((ROOT/'arithmetic-5849.json').read_text())
tree=json.loads((ROOT/'tree-5849.json').read_text())
receipts=ROOT/'covered-branches.json'
records=json.loads(receipts.read_text()) if receipts.exists() else []
done={r['tree_node'] for r in records if r['exit_code']==0}
table={}
i=0
for exp,price,bs in row['levels']:
    for floors,obs in bs:
        tags=[q for q,f in floors]
        for ord,raw,num,den,up in obs:
            k=(2**raw,num,den,*tags)
            assert k not in table
            table[k]=(i,2**exp,bool(up),ord)
        i+=1
assert len(table)==sum(k!=0 for s,k,cs in tree)==122
assert all(tuple(s) in table and table[tuple(s)][2]==(k==1) for s,k,cs in tree if k!=0)
for j,(st,kind,cs) in enumerate(tree):
    if kind!=3 or j in done:continue
    block,L,_,obs=table[tuple(st)];raw,n,d,*tags=st;name=f'Covered{j:03d}'
    while not (ROOT/f'Floor{block:03d}.olean').exists():
        time.sleep(2)
    code=f'''module
prelude
public import CoveredBranch
public import Floor{block:03d}
@[expose] public section
namespace WitegRow5849
open WitegCoveredBranch WitegForest WitegBranchNodes
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem covered_{j:03d} : coveredChildren
    (WitegSlabJump.jump {raw} ({n}*target.den) ({d}*target.num))
    ⟨{raw},{tags},⟨{n},{d}⟩⟩ (es{block:03d}.getD 0 []) =
    ({cs} : List (List Nat)).map decode := by
  apply recover
  have slab : WitegSlabJump.jump {raw} ({n}*target.den) ({d}*target.num) = {L} := by decide +kernel
  rw [slab]
  simp only [coveredChildren, WitegTinySort.mergeSort_eq]
  decide +kernel
#print axioms covered_{j:03d}
end WitegRow5849
'''
    fn=ROOT/(name+'.lean');fn.write_text(code);t=time.monotonic()
    proc=subprocess.run(['flock','/tmp/oma-b0c4-lean.lock','./run','-o',name+'.olean',fn.name],cwd=ROOT,capture_output=True,text=True)
    result={'tree_node':j,'arithmetic_observation':obs,'floor_block':block,'L':L,'children':len(cs),'source_sha256':sha256(fn.read_bytes()).hexdigest(),'exit_code':proc.returncode,'stdout':proc.stdout,'stderr':proc.stderr,'seconds':round(time.monotonic()-t,3)}
    records.append(result);receipts.write_text(json.dumps(records,indent=2)+'\n');print(j,block,len(cs),proc.returncode,result['seconds'],proc.stdout[:700],flush=True)
    if proc.returncode:raise SystemExit(1)
