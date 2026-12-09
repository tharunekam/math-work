from pathlib import Path
import subprocess,time,os,json,hashlib
root=Path(__file__).resolve().parent; env=dict(os.environ,PATH='/tmp/w47-sun-kernel/bin:'+os.environ['PATH'],LD_LIBRARY_PATH='/dev/shm/w50-4331-elf',LEAN_PATH=str(root)+':/tmp/route-compiler-init-2231',LEAN_NUM_THREADS='1',MIMALLOC_PURGE_DELAY='0',MIMALLOC_EAGER_COMMIT='0',MALLOC_ARENA_MAX='1')
rt='/tmp/w47-sun-kernel/bin/'
pin=subprocess.check_output([rt+'lean','--version'],env=env,text=True).strip()
for name in ('SignsOriginal','SignsRepaired','UnitOriginal','UnitRepaired'):
 src=(root/(name+'.lean')).read_text()
 pre='prelude\nimport Init.Data.Bool' if name.startswith('Signs') else 'prelude\nimport Init.Data.Nat.Bitwise.Lemmas\nimport Init.Data.Array.Lemmas'
 if name.startswith('Signs'):
  src=src.replace('private instance (b : Signs)', 'private instance allowedDecision (b : Signs)').replace('end Projection','#print axioms allowedDecision\nend Projection')
 src=src.replace('import Init',pre,1)
 nm='Stock'+name;(root/(nm+'.lean')).write_text(src)
 for exe,args in [('lean',['-j1','-M256','-DElab.async=false','-DwarningAsError=true','-o',nm+'.olean',nm+'.lean']),('leanchecker',[nm])]:
  cmd=['timeout','60','flock','-x','/tmp/lean-path-2233-2b25.lock',rt+exe]+args;tick=time.monotonic()
  p=subprocess.run(cmd,cwd=root,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT);t=p.stdout
  dest=root/(nm+'-'+exe);dest.with_suffix('.log').write_bytes(t);dest.with_suffix('.json').write_text(json.dumps({'version':pin,'source_sha256':hashlib.sha256(src.encode()).hexdigest(),'command':cmd,'exit':p.returncode,'seconds':round(time.monotonic()-tick,2)},indent=2)+'\n')
  print(nm,exe,p.returncode,t.decode()[:850],flush=True)
  if p.returncode:break
