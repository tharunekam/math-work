"""Verify every selected learned clause in the unchanged original 278-cell formula."""
from pathlib import Path
import subprocess,json,hashlib,sys
def sha(p):
    with p.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
root=Path('/home/agent/w117-ext3-2188');out=root/'learning-lineage';sys.path.insert(0,str(root))
from unproject import lift
results=json.load((out/'projected-inputs.json').open());origCount=21602
source_map=json.load((root/'source-map.json').open());steps=lift(root/'source-map.json',out/'two-stage-45.lrat',out/'guarded.lrat')
cpp=Path('/workspace/scratch/3a5d334baf73/green17-chunks-restored/lift_original.cpp')
text=cpp.read_text();assert 'std::ofstream output(argv[3]),learned(argv[4]);' in text
text=text.replace('std::ofstream output(argv[3]),learned(argv[4]);','std::ofstream output(argv[3]),learned(argv[4]),mapping(std::string(argv[3])+".mapping");')
text=text.replace('maps.push_back({new_id,support});','maps.push_back({new_id,support}); mapping << id << " " << new_id << "\\n";')
(out/'emit-map.cpp').write_text(text)
subprocess.run(['g++','-O2','-std=c++17',str(out/'emit-map.cpp'),'-o',str(out/'lift-map')],check=True)
with (out/'lifting.log').open('w') as log:
 subprocess.run([str(out/'lift-map'),str(root/'original.cnf'),str(out/'guarded.lrat'),str(out/'original.lrat'),str(out/'original.rows'),'0',*map(str,source_map['guard'])],check=True,stdout=log)
lookup=dict(tuple(map(int,l.split())) for l in (out/'original.lrat.mapping').read_text().splitlines())
shift=origCount+len(source_map['guard'])+len(source_map['extra_global_rows'])+len(source_map['boundary_forces'])-results['base_rows']
goals=[(p['doubly_lifted_id']+shift,p) for p in results['projected_saved_targets']]
assert all(k in lookup for k,_ in goals);actual={lookup[k]:v for k,v in goals};assert len(actual)==45
rows={}
with (out/'original.lrat').open() as f:
 for l in f:
  k=int(l.split(' ',1)[0])
  if k in actual:rows[k]=list(map(int,l.split(' 0 ',1)[0].split()[1:]))
assert len(rows)==45
selectors=list(range(279,324));supports=[];add=[selectors]
for (k,r),s in zip(rows.items(),selectors):
 ids=[]
 for l in r:
  add.append([-s,-l]);ids.append(origCount+len(add))
 supports.append(ids)
def line(row):return (' '.join(map(str,row))+' ' if row else '')+'0'
with (out/'verify.cnf').open('w') as w,(root/'original.cnf').open() as source:
 assert source.readline().strip()=='p cnf 278 21602'
 w.write(f'p cnf {selectors[-1]} {origCount+len(add)}\n')
 for l in source:w.write(l)
 for a in add:w.write(line(a)+'\n')
off=len(add)
with (out/'verify.lrat').open('w') as w,(out/'original.lrat').open() as f:
 idx=origCount+off
 for l in f:
  a,b=l.strip().split(' 0 ',1);old,*r=map(int,a.split());h=list(map(int,b.split()[:-1]))
  idx+=1;assert old+off==idx
  w.write(f'{idx} '+line(r)+' '+line([v+off if v>origCount else v for v in h])+'\n')
 finished=[]
 for (k,r),s,hs in zip(rows.items(),selectors,supports):
  idx+=1;finished.append(idx);w.write(f'{idx} '+line([-s])+' '+line(hs+[k+off])+'\n')
 idx+=1;w.write(f'{idx} 0 '+line(finished+[origCount+1])+'\n')
exe=Path('/workspace/scratch/3a5d334baf73/green17-analytic/runtime/lrat-trim/lrat-trim')
cmd=[str(exe),'--forward','--no-trim','--rup',str(out/'verify.cnf'),str(out/'verify.lrat')]
with (out/'external.log').open('w') as log:r=subprocess.run(cmd,stdout=log,stderr=subprocess.STDOUT)
assert r.returncode==20,r.returncode
receipt={'unchanged_original_sha256':sha(root/'original.cnf'),'source_only_tape_sha256':sha(out/'original.lrat'),'source_only_tape_bytes':(out/'original.lrat').stat().st_size,
 'source_replay_log':(out/'lifting.log').read_text(),'verified_original_consequences':[{'index':k,'literals':r,'from':actual[k]} for k,r in rows.items()],
 'typed_conditional_bridge':steps,'whole_2188_closed':False,'external_tool_sha256':sha(exe),'external_command':cmd,'external_exit':r.returncode,'external_stdout':(out/'external.log').read_text(),
 'external_instance_sha256':sha(out/'verify.cnf'),'external_lrat_sha256':sha(out/'verify.lrat')}
(out/'verified-45.json').write_text(json.dumps(receipt,indent=2)+'\n')
print('45 original consequences verified',receipt['source_replay_log'],flush=True)
