"""Restore eleven immutable completed intervals and publish only the missing scalar interval and final result."""
import base64, hashlib, importlib.util, json, os, re, subprocess, sys, zlib
from pathlib import Path
BASE=Path('research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/short-domain/direction-33-native/aperiodic-optional/class-expansion/all-vector-190')
SCOPE=BASE/'local1660'
LAST='825000-925771'
COMMIT='0b135a1aeec58a44bc49cd5076bbc737da2af5c2'
def digest(raw):return hashlib.sha256(raw).hexdigest()
def work():return Path(os.environ['W102_CONDITIONAL_WORK'])
def cli(*args,check=True):return subprocess.run(['git',*map(str,args)],stdout=subprocess.PIPE,stderr=subprocess.PIPE,check=check)
def exact(rec,method,lo,hi):
 d=json.loads(rec);assert d['specimen']==323 and d['condition']==[1297,33] and d['primary']==1660 and d['method']==method
 assert d['input']=='aa31a711a56d500041ef1d8a12be885331cc5ff0bb64b8096e90468b3c9a05fc'
 assert d['labels_sha256']=='af04632b58ff3bc9ce6e3101ae1f445db1650ce525e68c55a691f0c1f53760dc' and d['rules_sha256']=='6f669655fce3f1935e41b97f2fd69005d4f44b7aad37e4c705a05d677fde8fc2'
 b=zlib.decompress(base64.b64decode(d['possible_zlib_base64'],validate=True));s=d['stats']
 assert (s['begin'],s['end'],s['visited'])==(lo,hi,hi-lo) and len(b)==597872 and digest(b)==d['possible_sha256'] and sum(x.bit_count() for x in b)==s['possible_cells']
 return d,b
def latest_ranges(pub, branch):
 tree=SCOPE/'ranges'; path=SCOPE/'ranges/scalar/825000-925771.json'
 changes=cli('diff','--name-status',COMMIT,branch,'--',tree).stdout.decode().splitlines()
 if changes not in ([],['A\t'+str(path)]):raise ValueError('Changed frozen checkpoint')
 return bool(changes)
def publish(pub,path,raw):
 allowed={SCOPE/'ranges/scalar/825000-925771.json',SCOPE/'results/dual-all-vector-1660.json'}
 if path not in allowed:raise ValueError('invalid 1660 output path')
 import tempfile,time
 for attempt in range(24):
  old=pub.tip();has_last=latest_ranges(pub,old);existing=pub.at(old,path)
  if path.parent==SCOPE/'results':
   if not has_last:raise ValueError('Final scalar checkpoint absent')
   p=SCOPE/'ranges/scalar/825000-925771.json';last=pub.at(old,p)
   if last!=(work()/'ranges/1660/scalar/825000-925771.record.json').read_bytes():raise ValueError('Last scalar checkpoint changed')
  if existing is not None:
   if existing!=raw:raise ValueError('conflicting scientific checkpoint')
   return
  with tempfile.TemporaryDirectory() as tmp:
   env=dict(os.environ,GIT_INDEX_FILE=tmp+'/index')
   pub.git('read-tree',old,env=env);blob=pub.git('hash-object','-w','--stdin',data=raw).stdout.decode().strip()
   pub.git('update-index','--add','--cacheinfo','100644,'+blob+','+path.as_posix(),env=env)
   tree=pub.git('write-tree',env=env).stdout.decode().strip()
   new=pub.git('-c','user.name=W102 conditional vector census','-c','user.email=41898282+github-actions[bot]@users.noreply.github.com','commit-tree',tree,'-p',old,'-m','mo-460505: verify D33 primary1660 '+path.relative_to(SCOPE).as_posix()).stdout.decode().strip()
   assert pub.git('diff-tree','--no-commit-id','--name-only','-r',new).stdout.decode().splitlines()==[path.as_posix()]
   push=pub.git('push','origin',new+':refs/heads/'+pub.BRANCH,check=False)
   if not push.returncode:
    assert pub.at(new,path)==raw
    return
   if not any(v in push.stderr for v in (b'fetch first',b'non-fast-forward',b'cannot lock ref',b'expected',b'failed to update ref')):raise ValueError(push.stderr.decode()[:600])
  time.sleep(min(10,attempt+1))
 raise RuntimeError('W102 write conflicts persisted')
def main():
 assert os.environ['GITHUB_REPOSITORY']=='tharunekam/math-work' and os.environ['GITHUB_REF']=='refs/heads/research/math-fleet/w102'
 mode=sys.argv[1];spec=importlib.util.spec_from_file_location('publisher',BASE/'hosted-range.py');pub=importlib.util.module_from_spec(spec);spec.loader.exec_module(pub);pub.SCOPE=SCOPE
 if mode=='restore':
  branch=pub.tip();has_last=latest_ranges(pub,branch)
  done=pub.at(branch,SCOPE/'results/dual-all-vector-1660.json')
  if done is not None:
   q=json.loads(done);assert has_last and q['primary']==1660 and q['possible_nonnative_sha256']=='0a4c7123d95656d4cccd5ccf97c6ca4e39775734b9d2ebe75e5e7250fe71cead'
   assert q['methods']['scalar']['aggregate']==q['methods']['echelon']['aggregate'] and q['methods']['scalar']['aggregate']['visited']==925771 and q['methods']['scalar']['aggregate']['templates']==16159938
   assert set(q['methods'])=={'scalar','echelon'} and all(p['possible_sha256']==q['possible_nonnative_sha256'] for p in q['methods'].values())
   assert q['sources']['nonnative_search_sha256']=='aa31a711a56d500041ef1d8a12be885331cc5ff0bb64b8096e90468b3c9a05fc'
   exact(pub.at(branch,SCOPE/'ranges/scalar/825000-925771.json'),'scalar',825000,925771)
   with open(os.environ['GITHUB_OUTPUT'],'a') as f:print('done=true',file=f)
   return
  count=0
  for method in ('echelon','scalar'):
   for lo,hi in zip(pub.BOUNDS,pub.BOUNDS[1:]):
    name=f'{lo:06d}-{hi:06d}';p=SCOPE/'ranges'/method/(name+'.json')
    last=method=='scalar' and name==LAST
    if last and not has_last:continue
    rec=pub.at(branch if last else COMMIT,p);q,b=exact(rec,method,lo,hi)
    dest=work()/'ranges/1660'/method;dest.mkdir(parents=True,exist_ok=True)
    (dest/(name+'.bin')).write_bytes(b);(dest/(name+'.json')).write_text(json.dumps(q['stats'])+'\n');(dest/(name+'.record.json')).write_bytes(rec);count+=1
  assert count==(12 if has_last else 11)
 elif mode=='publish-range':
  _,_,key,method,location=sys.argv;assert key=='1660' and method in ('echelon','scalar')
  path=Path(location);assert path.resolve().parent==(work()/'ranges/1660'/method).resolve()
  m=re.fullmatch(r'(\d{6})-(\d{6})\.record\.json',path.name);assert m
  name=m[1]+'-'+m[2];target=SCOPE/'ranges'/method/(name+'.json')
  if name!=LAST or method!='scalar':
   assert path.read_bytes()==pub.at(COMMIT,target);return
  raw=path.read_bytes();exact(raw,method,int(m[1]),int(m[2]));publish(pub,target,raw)
 elif mode=='complete':
  raw=(work()/'output/dual-all-vector-1660.json').read_bytes();q=json.loads(raw)
  assert q['primary']==1660 and q['sources']['nonnative_search_sha256']=='aa31a711a56d500041ef1d8a12be885331cc5ff0bb64b8096e90468b3c9a05fc'
  for a in q['methods'].values():assert a['possible_sha256']==q['possible_nonnative_sha256']=='0a4c7123d95656d4cccd5ccf97c6ca4e39775734b9d2ebe75e5e7250fe71cead' and a['aggregate']['visited']==925771 and a['aggregate']['templates']==16159938
  assert q['methods']['echelon']['aggregate']==q['methods']['scalar']['aggregate']
  publish(pub,SCOPE/'results/dual-all-vector-1660.json',raw)
 else:raise ValueError(mode)
if __name__=='__main__':main()
