"""Certify the entire indexed tree from the first root under three geometric premises."""
from hashlib import sha256
from pathlib import Path
import json,subprocess,time
root=Path(__file__).resolve().parent;tree=json.loads((root/'tree-5849.json').read_text());indices={tuple(s):i for i,(s,_,_) in enumerate(tree)}
assert len(indices)==len(tree) and all(indices[tuple(c)]>i for i,(s,k,cs) in enumerate(tree)for c in cs)
branches={r['tree_node']:r['floor_block'] for r in json.loads((root/'covered-branches.json').read_text()) if r['exit_code']==0}
recfile=root/'guarded-closure-verified.json';results=json.loads(recfile.read_text()) if recfile.exists() else [];done={r['module'] for r in results if r['exit_code']==0}
previous=None
for batch,start in enumerate(range(len(tree)-1,-1,-6)):
    name=f'ClosurePart{batch:03d}';ids=list(range(start,max(-1,start-6),-1))
    imports=['RowClosure'] if previous is None else [previous]
    imports += [f'Covered{i:03d}' for i in ids if tree[i][1]==3]
    out='module\nprelude\n'+''.join(f'public import {m}\n' for m in imports)+'''@[expose] public section
namespace WitegRow5849
open WitegForest WitegPrimePoolCover
set_option maxRecDepth 100000
set_option maxHeartbeats 0
'''
    for i in ids:
        s,kind,cs=tree[i];raw,n,d,*tags=s;st=f'⟨{raw},{tags},⟨{n},{d}⟩⟩'
        out+=f'theorem avoids_{i:03d} {{R : State → Prop}} (sound : LocalSound R) : ¬ R {st} := by\n'
        if kind==0:out+='  exact sound.lower _ (by decide +kernel)\n'
        elif kind==1:out+='  exact sound.upper all_arithmetic_floors _ (by decide +kernel)\n'
        elif kind==3:
            k=branches[i];out+=f'  apply shrink sound (s := {st}) (e := es{k:03d}.getD 0 []) (hs := covered_{i:03d})\n'
            out+='  · unfold CanExpand\n    decide +kernel\n'
            out+=f'  · exact first_checked floors_{k:03d}\n'
            term='every_nil (P:=avoided R)'
            for c in reversed(cs):term=f'every_cons (P:=avoided R) (x:=WitegBranchNodes.decode {c}) (avoids_{indices[tuple(c)]:03d} sound) ({term})'
            out+=f'  · exact {term}\n'
        else:raise AssertionError(kind)
    if ids[-1]==0:
        out+='''/-- The complete 130-state first row, reduced to the three explicit
geometric implications collected in LocalSound. -/
theorem root_excluded {R : State → Prop} (sound : LocalSound R) :
    ¬ R ⟨2048,[31,223,607],Fraction.one⟩ := avoids_000 sound
#print axioms root_excluded
'''
    out+='end WitegRow5849\n';path=root/(name+'.lean');path.write_text(out)
    if name not in done:
        start_time=time.monotonic();proc=subprocess.run(['flock','/tmp/oma-b0c4-lean.lock','./run','-o',name+'.olean',path.name],cwd=root,capture_output=True,text=True)
        results.append({'module':name,'tree_nodes':ids,'sha256':sha256(path.read_bytes()).hexdigest(),'seconds':round(time.monotonic()-start_time,3),'exit_code':proc.returncode,'stdout':proc.stdout,'stderr':proc.stderr});recfile.write_text(json.dumps(results,indent=2)+'\n')
        print(name,proc.returncode,round(time.monotonic()-start_time,3),proc.stdout[:1200],flush=True)
        if proc.returncode:raise SystemExit(1)
    previous=name
