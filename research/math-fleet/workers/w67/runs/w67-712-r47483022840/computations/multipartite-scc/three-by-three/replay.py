from pathlib import Path
from hashlib import sha1,sha256
from tempfile import TemporaryDirectory
import gzip,subprocess,sys,json
d=Path(__file__).resolve().parent
def blob(p):
 x=p.read_bytes();return sha1(b'blob '+str(len(x)).encode()+b'\0'+x).hexdigest()
def invoke(cmd):
 p=subprocess.run(list(map(str,cmd)),text=True,capture_output=True)
 assert p.returncode==0 and not p.stderr,(p.stdout,p.stderr)
 return dict(command=list(map(str,cmd)),stdout=p.stdout,stderr=p.stderr,exit_status=p.returncode)
v=invoke([sys.executable,d/'enumerate_types.py']);data=json.loads(v['stdout'])
assert data['strong']==102 and data['reduced']==84 and data['orbits']=={'84':12,'85':72} and data['twin_reductions']=={'(2, 2)':18}
assert [len(t['mincovers'])for t in data['cases']]==[64,25]
with TemporaryDirectory()as tmp:
 p=Path(tmp);casefile=p/'input.txt';exe=p/'check'
 with casefile.open('w')as f:
  for c in data['cases']:
   print(c['matrix'],*c['rows'],len(c['mincovers']),file=f)
   for cover in c['mincovers']:print(len(cover),*cover,file=f)
 build=invoke(['g++','-pipe','-O3','-std=c++20',d/'check.cpp','-o',exe])
 runs=[]
 for K in [6,2]:
  for case in data['cases']:
   m=case['matrix'];tree=p/f'tree{m}-{K}';done=invoke([exe,casefile,m,K,12,0,64,tree])
   n,k,first,stop,roots,nodes,bern,short,splits,polars,depth=map(int,done['stdout'].split())
   assert (n,k,first,stop,roots)==(m,K,0,64,46080) and nodes==bern+short+splits
   t=tree.read_bytes();assert len(t)==nodes
   stack=[];cnt={ord('S'):0,ord('J'):0,ord('B'):0};complete=actualdepth=0
   for ch in t:
    if not stack:stack.append(0);complete+=1
    level=stack.pop();actualdepth=max(actualdepth,level);cnt[ch]+=1
    if ch==ord('S'):stack.extend([level+1,level+1])
   assert not stack and (complete,actualdepth,cnt[ord('S')],cnt[ord('J')],cnt[ord('B')])==(roots,depth,splits,short,bern)
   out=d/f'tree-{m}-{K}.txt.gz';out.write_bytes(gzip.compress(t,compresslevel=9,mtime=0))
   assert gzip.decompress(out.read_bytes())==t
   runs.append(dict(**done,root_simplexes=roots,certified_bernstein_leaves=bern,short_mass_leaves=short,bisections=splits,polar_evaluations=polars,maximum_depth=depth,tree_sha256=sha256(t).hexdigest(),tree_gzip_git_blob=blob(out)))
report=dict(source_git_blobs={f:blob(d/f)for f in ['enumerate_types.py','check.cpp','replay.py']},classification=v,build=build,runs=runs)
dest=Path(sys.argv[1]);dest.write_text(json.dumps(report,indent=2)+'\n')
print(blob(dest),[(q['certified_bernstein_leaves'],q['maximum_depth'])for q in runs])
