from pathlib import Path
import gzip,hashlib,json,tempfile,subprocess,resource,time
D=Path(__file__).resolve().parent;R=D.parents[3];form=R/'input/inputs/formula.cnf';sha=lambda b:hashlib.sha256(b).hexdigest()
p=json.loads((D/'entire-25-prefix.json').read_bytes());source=gzip.decompress((D/'entire-25-prefix.ptree.gz').read_bytes());assert sha(source)==p['raw_sha256']
guard=[-263,-264,-265,-266,-267,-269,-270,-272,276,-259,260,-247,245,-229,238,-207,202,219];initial=guard[:];assert set(guard)|set([-262,-268,-271,-273,-274,-275,-232])==set(p['guard'])
def limit_core():resource.setrlimit(resource.RLIMIT_CORE,(0,0))
def test(path,qs):
 before=time.monotonic();p=subprocess.run([str(R/'checked_tree'),str(form),str(path),*map(str,qs)],text=True,capture_output=True,preexec_fn=limit_core)
 return dict(exit=p.returncode,seconds=round(time.monotonic()-before,3),audit=json.loads(p.stdout) if p.returncode==0 else None,stderr=p.stderr[-400:])
with tempfile.TemporaryDirectory(dir='/dev/shm') as td:
 t=Path(td)/'tree';t.write_bytes(source);base=test(t,guard);assert base['audit']['verified']
 d=dict(original_formula_sha256=sha(form.read_bytes()),combined_source_tape_sha256=sha(source),source_checker_sha256=sha((R/'checked_tree.cpp').read_bytes()),native_checker_sha256=sha((R/'checked_tree').read_bytes()),initial_25=p['guard'],initial_18=guard,source_replay_of_18=base,deletions=[])
 (D/'guard-minimization.json').write_text(json.dumps(d,indent=2)+'\n')
 print('18 literals',base['audit'],flush=True)
 for l in [219,202,238,245,260,276]+[v for v in initial if v<0]:
  candidate=[v for v in guard if v!=l];result=test(t,candidate)
  if result['exit']==0:assert result['audit']['verified'];guard=candidate
  d['deletions'].append(dict(candidate_literal=l,guard=candidate,**result));d['strongest_verified_guard']=guard
  (D/'guard-minimization.json').write_text(json.dumps(d,indent=2)+'\n')
  print('remove',l,result['exit'],'new width',len(guard),flush=True)
