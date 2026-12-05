from pathlib import Path
import hashlib,json,os,shutil,subprocess,time
here=Path(__file__).resolve().parent
root=here.parents[3]
default=root/'checker-runtime/lean/bin/lean'
lean=Path(os.environ.get('LEAN') or (str(default) if default.is_file() else shutil.which('lean') or 'lean'))
version=subprocess.check_output([str(lean),'--version'],text=True)
assert 'version 4.33.1' in version and '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in version
env={**os.environ,'LEAN_PATH':os.pathsep.join(map(str,[here,here.parent,here.parent/'sharp',here.parent/'boundary']))}
def call(args,feed=None):
 p=subprocess.run([str(lean),'-j1',*args],cwd=here,env=env,text=True,input=feed,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
 return p.returncode,p.stdout
def run(name):
 src=here/(name+'.lean');obj=src.with_suffix('.olean')
 for attempt in range(25):
  if shutil.disk_usage(here).free<1_500_000:time.sleep(8);continue
  rc,out=call(['-o',obj.name,src.name])
  print(name,rc,out,flush=True)
  if rc or 'sorryAx' in out:
   (here/(name+'.log')).write_text(out);raise SystemExit(1)
  if not obj.exists() or obj.stat().st_size<20000:time.sleep(6);continue
  targets=['Ramsey552.'+name+'.'+l.split()[-1] for l in src.read_text().splitlines() if l.startswith('#print axioms')]
  rc,fresh=call(['--stdin'],'import '+name+'\n'+''.join('#print axioms '+t+'\n' for t in targets))
  if rc or any(t not in fresh for t in targets):
   print('fresh import',rc,fresh,flush=True);time.sleep(6);continue
  assert 'sorryAx' not in fresh and 'error:' not in fresh
  (here/(name+'.log')).write_text(out)
  h=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
  data={'source_sha256':h(src),'object_sha256':h(obj),'source_bytes':src.stat().st_size,
      'object_bytes':obj.stat().st_size,'fresh_import':fresh,'compiler':call(['--version'])[1]}
  (here/(name+'-kernel.json')).write_text(json.dumps(data,indent=2)+'\n')
  break
 else:raise SystemExit('no healthy native object was produced')
for n in __import__('sys').argv[1:] or ['FullTableExceptNine','NineClassGraph','NineRingLift','NineOrder']:run(n)
