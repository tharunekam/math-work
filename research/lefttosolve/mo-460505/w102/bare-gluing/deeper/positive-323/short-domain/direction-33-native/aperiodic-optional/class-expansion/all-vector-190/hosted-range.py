from pathlib import Path
import base64,hashlib,json,os,random,re,subprocess,sys,tempfile,time,zlib
BRANCH='research/math-fleet/w102'
BASE=Path('research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/short-domain/direction-33-native/aperiodic-optional/class-expansion/all-vector-190')
SCOPE=BASE/'hosted1664'
BOUNDS=(0,25000,225000,425000,625000,825000,925771)
REPO=os.environ.get('GITHUB_WORKSPACE','.')
def git(*args,data=None,check=True,env=None):
 return subprocess.run(['git','-C',REPO,*args],input=data,stdout=subprocess.PIPE,stderr=subprocess.PIPE,check=check,env=env)
def sha(raw):return hashlib.sha256(raw).hexdigest()
def tip():
 git('fetch','--quiet','--depth=1','origin','refs/heads/'+BRANCH)
 return git('rev-parse','FETCH_HEAD').stdout.decode().strip()
def at(commit,path):
 p=git('show',commit+':'+path.as_posix(),check=False)
 if p.returncode==0:return p.stdout
 if b'does not exist' in p.stderr or b'exists on disk' in p.stderr:return None
 raise RuntimeError(p.stderr.decode()[:1000])
def publish(path,raw):
 if not path.is_relative_to(SCOPE/'ranges') and path!=SCOPE/'results/dual-all-vector-1664.json':raise ValueError('Path outside designated scientific output')
 for attempt in range(30):
  parent=tip();old=at(parent,path)
  if old is not None:
   if old!=raw:raise ValueError('Existing checkpoint changed at '+str(path))
   return
  with tempfile.TemporaryDirectory() as tmp:
   env=dict(os.environ,GIT_INDEX_FILE=tmp+'/index')
   git('read-tree',parent,env=env);blob=git('hash-object','-w','--stdin',data=raw).stdout.decode().strip()
   git('update-index','--add','--cacheinfo','100644,'+blob+','+path.as_posix(),env=env)
   tree=git('write-tree',env=env).stdout.decode().strip()
   commit=git('-c','user.name=W102 conditional vector census','-c','user.email=41898282+github-actions[bot]@users.noreply.github.com',
       'commit-tree',tree,'-p',parent,'-m','mo-460505: certify D33 primary1664 '+path.relative_to(SCOPE).as_posix()).stdout.decode().strip()
   changed=git('diff-tree','--no-commit-id','--name-only','-r',commit).stdout.decode().splitlines()
   if changed!=[path.as_posix()]:raise RuntimeError('Unscoped staging')
   pushed=git('push','origin',commit+':refs/heads/'+BRANCH,check=False)
   if not pushed.returncode:
    if at(commit,path)!=raw:raise ValueError('Invalid committed data')
    return
   if not any(b in pushed.stderr for b in (b'fetch first',b'non-fast-forward',b'cannot lock ref',b'expected',b'failed to update ref')):raise RuntimeError(pushed.stderr.decode()[:1000])
  time.sleep(min(12,attempt+1)+random.random())
 raise RuntimeError('Could not append after competing fast-forwards')
def validate(raw,k,method,lo,hi,work):
 q=json.loads(raw);assert q['specimen']==323 and q['condition']==[1297,33] and q['primary']==k==1664 and q['method']==method
 assert q['input']==json.loads((work/'input1664/input.json').read_bytes())['nonnative_search_sha256']
 assert q['labels_sha256']=='af04632b58ff3bc9ce6e3101ae1f445db1650ce525e68c55a691f0c1f53760dc'
 assert q['rules_sha256']==sha((Path(os.environ['W102_VERIFIED_SHARED'])/'absolute/signed-rules.txt').read_bytes())
 z=zlib.decompress(base64.b64decode(q['possible_zlib_base64'],validate=True));stat=q['stats']
 assert len(z)==597872 and sha(z)==q['possible_sha256'] and sum(x.bit_count() for x in z)==stat['possible_cells']
 assert (stat['begin'],stat['end'],stat['visited'])==(lo,hi,hi-lo)
 return q,z
def main():
 assert os.environ['GITHUB_REPOSITORY']=='tharunekam/math-work' and os.environ['GITHUB_REF']=='refs/heads/'+BRANCH
 work=Path(os.environ['W102_CONDITIONAL_WORK']);mode=sys.argv[1];k=1664
 if mode=='restore':
  request=json.loads(Path(sys.argv[2]).read_bytes());head=tip();result=git('rev-parse','--verify',head+':'+(SCOPE/'ranges').as_posix(),check=False)
  tree=result.stdout.decode().strip() if result.returncode==0 else None
  if tree!=request['records_tree']:raise RuntimeError('Superseded or overlapping continuation request')
  for method in ('echelon','scalar'):
   for lo,hi in zip(BOUNDS,BOUNDS[1:]):
    name=f'{lo:06d}-{hi:06d}';p=SCOPE/'ranges'/method/(name+'.json');raw=at(head,p)
    if raw is None:continue
    q,z=validate(raw,k,method,lo,hi,work);dest=work/'ranges'/str(k)/method;dest.mkdir(parents=True,exist_ok=True)
    (dest/(name+'.bin')).write_bytes(z);(dest/(name+'.json')).write_text(json.dumps(q['stats'])+'\n');(dest/(name+'.record.json')).write_bytes(raw)
 elif mode=='publish-range':
  _,_,key,method,location=sys.argv;assert int(key)==k and method in ('echelon','scalar');p=Path(location);m=re.fullmatch(r'(\d{6})-(\d{6})\.record\.json',p.name);assert m
  lo,hi=map(int,m.groups());assert (lo,hi) in zip(BOUNDS,BOUNDS[1:]);assert p.resolve().parent==(work/'ranges'/str(k)/method).resolve()
  raw=p.read_bytes();validate(raw,k,method,lo,hi,work);publish(SCOPE/'ranges'/method/(m.group(1)+'-'+m.group(2)+'.json'),raw)
 elif mode=='complete':
  raw=(work/'output/dual-all-vector-1664.json').read_bytes();q=json.loads(raw);assert q['primary']==k
  assert q['methods']['echelon']['aggregate']==q['methods']['scalar']['aggregate'] and q['methods']['scalar']['aggregate']['visited']==925771
  assert q['methods']['echelon']['possible_sha256']==q['methods']['scalar']['possible_sha256']
  publish(SCOPE/'results/dual-all-vector-1664.json',raw)
 else:raise ValueError(mode)
if __name__=='__main__':main()
