"""Kernel-check the exact source closure in an empty directory and freshly import the new declarations."""
import hashlib,json,os,pathlib,re,shutil,subprocess,sys,tempfile
here=pathlib.Path(__file__).resolve().parent
base=pathlib.Path(sys.argv[1]).resolve() if len(sys.argv)>1 else (here.parent/'edge-distance')
base_manifest=json.loads((base/'sources.json').read_text())
manifest=json.loads((here/'sources.json').read_text())
sources={name:(base,row) for name,row in base_manifest.items()}
sources.update({name:(here,row) for name,row in manifest.items()})
lean=os.environ.get('LEAN') or shutil.which('lean') or 'lean'
ver=subprocess.check_output([lean,'--version'],text=True).strip()
assert 'version 4.33.1' in ver and '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in ver
sha=lambda b:hashlib.sha256(b).hexdigest()
report={'compiler':ver,'source_logs':{},'sources':{},'objects':{}}
with tempfile.TemporaryDirectory(prefix='global-edge-') as tmp:
 dest=pathlib.Path(tmp)
 env={**os.environ,'LEAN_PATH':str(dest)}
 def build(name):
  if name in report['objects']:return
  owner,row=sources[name]
  raw=(owner/(name+'.lean')).read_bytes()
  assert sha(raw)==row['sha256']
  for mod in re.findall(rb'^import\s+(\S+)\s*$',raw,re.M):
   target=mod.decode()
   if target in sources:build(target)
   else:assert target.split('.',1)[0] in {'Std','Init','Lean'},target
  src=dest/(name+'.lean');src.write_bytes(raw)
  obj=src.with_suffix('.olean')
  r=subprocess.run([lean,'-j1','-M1400','-o',obj.name,src.name],cwd=dest,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
  assert r.returncode==0 and obj.stat().st_size and all(s not in r.stdout for s in (b'sorryAx',b'warning:',b'error:')),(name,r.stdout)
  report['sources'][name]=sha(raw);report['objects'][name]=sha(obj.read_bytes());report['source_logs'][name]=r.stdout.decode()
 for name in manifest:build(name)
 names=[n for v in manifest.values() for n in v['theorems']]
 probe=''.join('import '+m+'\n' for m in manifest)+''.join('#check '+n+'\n#print axioms '+n+'\n' for n in names)
 r=subprocess.run([lean,'-j1','-M1400','--stdin'],cwd=dest,env=env,input=probe,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
 assert r.returncode==0 and all(s not in r.stdout for s in ('sorryAx','warning:','error:')),r.stdout
 ax={n:sorted(a.strip() for a in xs.split(',') if a.strip()) for n,xs in re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",r.stdout)}
 assert set(ax)==set(names) and len(names)==len(set(names)) and all(set(v)<={'Classical.choice','propext','Quot.sound'} for v in ax.values())
 report.update({'declarations':ax,'fresh_log':r.stdout,'verdict':'accepted'})
print(json.dumps(report,indent=2))
