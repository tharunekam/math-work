"""Check one complete AP template in an isolated ordinary Lean environment."""
from pathlib import Path
import gzip,hashlib,io,json,os,re,subprocess,sys,tarfile,zipfile
from intervals import replay
D=Path(sys.argv[1]).resolve();n=int(sys.argv[2]);S=Path('check');S.mkdir(exist_ok=True);R=Path('receipts');R.mkdir(exist_ok=True)
sha=lambda b:hashlib.sha256(b).hexdigest()
m=D/('template'+str(n));z=zipfile.ZipFile(m/'staged-sources.zip');info=json.loads(z.read('staged-manifest.json'));partition=json.loads(z.read('partition.json'));lo,hi=info['lower'],info['upper']
assert len(info['modules'])==len(set(info['modules'])) and hi-lo+1==n and info['generated_cut_count']==partition['chunk_count']
raw=gzip.decompress((D/'outputs'/(str(lo)+'-'+str(hi)+'.u16.gz')).read_bytes());assert sha(raw)==info['binary']==partition['binary_sha256']
numeric=replay(raw,info['normalized_seed'],n);assert numeric['nodes']==partition['true_AP_words']==info['checked_preorder_nodes']
assert [x+lo for x in info['normalized_seed']]==[202,240,217,234,276,260,253,211]
for name,h in info['source_sha256'].items():
 b=z.read(name+'.lean');assert sha(b)==h;(S/(name+'.lean')).write_bytes(b)
mods=list(info['modules'])
if n==256:
 extra=zipfile.ZipFile(m/'transfer-sources.zip')
 for name in ['APWindow','APAnyPattern','CenterTransfers']:(S/(name+'.lean')).write_bytes(extra.read(name+'.lean'))
 mods.extend(['APWindow','APAnyPattern','CenterTransfers'])
for name in mods:
 cmd=['lean','-j1','-o',name+'.olean',name+'.lean']
 print('checking',name,flush=True)
 t=R/(name+'.time');res=subprocess.run(['/usr/bin/time','-f','%e %M %x','-o',str(t.resolve()),*cmd],cwd=S,env=dict(os.environ,LEAN_PATH=str(S.resolve())),capture_output=True,text=True)
 txt=res.stdout+res.stderr;(R/(name+'.log')).write_text(txt)
 assert res.returncode==0 and not re.search(r'error:|warning:|sorryAx',txt),(name,res.returncode,txt[-1000:])
 if name in ['APCore','APJoined','CenterTransfers']:
  axioms=re.findall(r'depends on axioms: \[([^\]]*)\]',txt)
  assert axioms and all({v.strip() for v in ax.split(',')}<={'propext','Quot.sound','Classical.choice'} for ax in axioms)
 if name=='APJoined':assert f'GreenAP{n}.templateEight' in txt
 if name=='CenterTransfers':assert 'Green17Centered.allForward' in txt and 'Green17Centered.allBackward' in txt
 with (R/'commands.txt').open('a') as f:f.write(' '.join(cmd)+'\n')
seen={}
with tarfile.open(R/'source-objects.tgz','w:gz') as out:
 for name in mods:
  for ext in ['lean','olean']:
   p=S/(name+'.'+ext);seen[p.name]=sha(p.read_bytes());out.add(p,arcname=p.name)
(R/'verified.json').write_text(json.dumps(dict(head=os.environ['GITHUB_SHA'],lean=subprocess.check_output(['lean','--version'],text=True).strip(),native=numeric,template=info,modules=mods,sources_and_objects=seen,bundle_sha256=sha((R/'source-objects.tgz').read_bytes()),canonical_ap_logs={m:(R/(m+'.log')).read_text() for m in ['APJoined']+(['CenterTransfers'] if n==256 else [])}),indent=2)+'\n')
