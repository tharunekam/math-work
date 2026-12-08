from pathlib import Path
from hashlib import sha256
import json,subprocess,time
root=Path(__file__).resolve().parent;row=json.loads((root/'arithmetic-5849.json').read_text());i=0
recfile=root/'floor-bridge-verified.json';result=json.loads(recfile.read_text()) if recfile.exists() else []
done={r['module'] for r in result if r['exit_code']==0}
def build(name,src):
 if name in done:return
 path=root/(name+'.lean');path.write_text(src)
 t=time.monotonic();p=subprocess.run(['flock','/tmp/oma-b0c4-lean.lock','./run','-o',name+'.olean',path.name],cwd=root,capture_output=True,text=True)
 result.append({'module':name,'sha256':sha256(path.read_bytes()).hexdigest(),'seconds':round(time.monotonic()-t,3),'exit_code':p.returncode,'stdout':p.stdout,'stderr':p.stderr});recfile.write_text(json.dumps(result,indent=2)+'\n');print(name,p.returncode,p.stdout[:600],flush=True)
 if p.returncode:raise SystemExit(1)
for level,(_,_,bs) in enumerate(row['levels']):
 idxs=list(range(i,i+len(bs)));i+=len(bs)
 form='every_nil'
 for j in reversed(idxs):form=f'every_cons ⟨es{j:03d}, floors_{j:03d}⟩ ({form})'
 s='module\nprelude\npublic import FloorBridge\n'+''.join(f'public import Floor{j:03d}\n' for j in idxs)+f'''@[expose] public section
namespace WitegRow5849
theorem floor_level_{level:02d} : HasFloors WitegPruneRow5849.lv{level} :=
  {form}
end WitegRow5849
'''
 build(f'FloorLevel{level:02d}',s)
form='every_nil'
for lev in reversed(range(len(row['levels']))):form=f'every_cons floor_level_{lev:02d} ({form})'
s='module\nprelude\n'+''.join(f'public import FloorLevel{lev:02d}\n' for lev in range(len(row['levels'])))+f'''@[expose] public section
namespace WitegRow5849
/-- For every individual arithmetic block in this entire kernel-verified row,
the actual tag list and the exact floors of precisely that block are reconstructed
from six certified geometric donor slabs. -/
theorem all_arithmetic_floors : ∀ level ∈ WitegPruneRow5849.levels, HasFloors level :=
  {form}
#print axioms all_arithmetic_floors
end WitegRow5849
'''
build('AllFloors5849',s)
