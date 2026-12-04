"""Recompile the entire local import chain from source in a fresh directory."""
from pathlib import Path
import tempfile,subprocess,hashlib,json,os,sys
R=Path(__file__).resolve().parents[2];RT=Path('/workspace/scratch/993f2fea07fd/lean-env')
sha=lambda x:hashlib.sha256(x.read_bytes()).hexdigest()
P=RT/'formal-conjectures';inc=sorted((P/'.lake/packages').glob('*/.lake/build/lib/lean'))+[P/'.lake/build/lib/lean']
rows=[]
with tempfile.TemporaryDirectory() as loc:
 t=Path(loc)
 for n in ['Transport','SeamDivisors','CertifiedOverlap']:
  p=t/(n+'.lean');p.write_bytes((R/'c'/p.name).read_bytes());o=t/(n+'.olean')
  env=dict(os.environ,LEAN_PATH=':'.join(map(str,[t]+inc)))
  z=subprocess.run(['flock','--shared','--timeout','30','--conflict-exit-code','75',str(RT/'runtime.lock'),str(RT/'lean-4.33.1-linux/bin/lean'),p.name,'-o',o.name],cwd=t,env=env,capture_output=True)
  assert z.returncode==0 and not z.stderr,(n,z.returncode,z.stderr,z.stdout)
  a=z.stdout.decode().splitlines(); assert a and all(q.endswith('depends on axioms: [propext, Classical.choice, Quot.sound]') for q in a)
  rows.append(dict(module=n,source_sha256=sha(p),output_olean_sha256=sha(o),axiom_reports=a,process_exit=0,stderr_empty=True))
print(json.dumps(dict(lean='4.33.1',formal_conjectures_commit='9097e2f90e66d2f6244209cb1c07f7120d17ec53',mathlib_commit='0df444a360eaa60ab8c11dca51a86af692955474',source_only_import_rebuild=True,modules=rows),indent=2))
