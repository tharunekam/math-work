"""Resolve a few Git objects from local pack indexes without following shared alternates."""
from pathlib import Path
import bisect, hashlib, json, os, shutil, struct, subprocess, sys, zlib

out=Path(__file__).resolve().parent
gitdir=out/'tips.git'
refs=json.loads((out/'local-cover.json').read_text())
known=[k for k,x in refs.items() if x['code']]
env={**os.environ,'GIT_NO_LAZY_FETCH':'1','GIT_ALLOW_PROTOCOL':'file'}
def git(*args, check=True):
 return subprocess.run(['git','--no-lazy-fetch','--git-dir='+str(gitdir),*args],env=env,capture_output=True,check=check)
pool=set()
for root in ['/workspace/scratch','/tmp']:
 for name,ds,_ in os.walk(root,followlinks=False):
  p=Path(name)
  if len(p.relative_to(root).parts)>6: ds[:]=[]
  ds[:]=[x for x in ds if x not in ('node_modules','.lake','__pycache__','lean-4.33.1-linux','.cache') and 'fleet-w04' not in x and 'w04-fleet' not in x]
  if p.name=='objects' and (p/'pack').is_dir():
   if not any('fleet-w04' in x or 'w04-fleet' in x for x in p.resolve().parts):pool.add(p)
   ds[:]=[]
indexes=[idx for p in pool for idx in (p/'pack').glob('*.idx') if not idx.is_symlink()]
def file_has(idx,oid):
 h=bytes.fromhex(oid)
 with idx.open('rb') as fp:
  if fp.read(8)!=b'\xfftOc\0\0\0\2':return False
  fan=struct.unpack('>256I',fp.read(1024))
  start=0 if h[0]==0 else fan[h[0]-1]; end=fan[h[0]]
  fp.seek(1032+20*start)
  names=fp.read(20*(end-start))
  return any(names[i:i+20]==h for i in range(0,len(names),20))
def install(oid):
 if git('cat-file','-e',oid,check=False).returncode==0:return True
 for p in pool:
  loc=p/oid[:2]/oid[2:]
  if not loc.is_file() or loc.is_symlink():continue
  raw=zlib.decompress(loc.read_bytes());assert hashlib.sha1(raw).hexdigest()==oid
  dst=gitdir/'objects'/oid[:2]/oid[2:]
  dst.parent.mkdir(exist_ok=True);shutil.copyfile(loc,dst);return True
 for idx in indexes:
  if file_has(idx,oid):
   for f in [idx,idx.with_suffix('.pack')]:
    dst=gitdir/'objects/pack'/f.name
    if not dst.exists():dst.symlink_to(f.resolve())
   assert git('cat-file','-e',oid).returncode==0
   return True
 return False
for h in known:
 if not install(h):print(h,'commit absent');continue
 raw=git('cat-file','commit',h).stdout
 assert hashlib.sha1(b'commit '+str(len(raw)).encode()+b'\0'+raw).hexdigest()==h
 root=raw.splitlines()[0][5:].decode()
 if not install(root):print(h,'root absent',root);continue
 row=git('ls-tree',h,'--','proofs').stdout
 proofstree=row.split()[2].decode()
 if not install(proofstree):print(h,'proofs tree absent',proofstree);continue
 print(h,'all commit/root/proof trees verified')
