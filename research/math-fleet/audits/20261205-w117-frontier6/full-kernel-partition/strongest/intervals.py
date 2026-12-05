"""Localize the independently verified eight-red AP obstruction and enumerate only valid affine images."""
from pathlib import Path
import json,gzip,hashlib,subprocess,tempfile,resource,time
D=Path(__file__).resolve().parent;R=D.parents[1];sha=lambda b:hashlib.sha256(b).hexdigest()
src=(R/'input/inputs/formula.cnf').read_bytes();assert sha(src)=='0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729'
rows=[tuple(map(int,l.split()[:-1])) for l in src.decode().splitlines()[1:21461]]
guard=json.loads((D/'eight-positive.json').read_bytes())['guard']
directory=D/'affine-eight';directory.mkdir(exist_ok=True)
def no_core():resource.setrlimit(resource.RLIMIT_CORE,(0,0))
with tempfile.TemporaryDirectory() as temp:
 t=Path(temp);form=t/'case.cnf';out=t/'out'
 for file,name in [('original_tree.cpp','gen'),('checked_tree.cpp','check')]:
  s=(R/file).read_text()
  if name=='gen':s=s.replace('if (header!="p cnf 278 21602")','std::istringstream hs(header);std::string p,c; int vars, N;hs>>p>>c>>vars>>N; if(p!="p"||c!="cnf"||vars!=278||N<=0)').replace('if(clauses.size()!=21602)','if(clauses.size()!=static_cast<std::size_t>(N))')
  else:s=s.replace('if(hdr!="p cnf 278 21602")','std::istringstream hs(hdr);std::string p,c;int vars,N;hs>>p>>c>>vars>>N;if(p!="p"||c!="cnf"||vars!=278||N<=0)').replace('if(db.size()!=21603)','if(db.size()!=static_cast<std::size_t>(N+1))')
  (t/(name+'.cpp')).write_text('#include <sstream>\n'+s);subprocess.run(['g++','-O3','-std=c++20',str(t/(name+'.cpp')),'-o',str(t/name)],check=True)
 facts=[];best=None
 def census(lo,hi,cap):
  global best
  chosen=[r for r in rows if lo<=abs(r[0]) and abs(r[-1])<=hi]
  assert all(all(lo<=abs(x)<=hi for x in r) for r in chosen)
  raw=('p cnf 278 '+str(len(chosen))+'\n'+''.join(' '.join(map(str,(*r,0)))+'\n' for r in chosen)).encode();form.write_bytes(raw)
  started=time.monotonic();p=subprocess.run([str(t/'gen'),str(form),str(out),str(cap),*map(str,guard)],capture_output=True,text=True);ans=json.loads(p.stdout)
  assert ans['complete']==(p.returncode==0)
  r=dict(lo=lo,hi=hi,window=hi-lo+1,original_cell_guard=guard,ap_rows=len(chosen),cnf_sha256=sha(raw),budget=cap,search=ans,search_seconds=round(time.monotonic()-started,3))
  if ans['complete']:
   proof=out.read_bytes();verified=json.loads(subprocess.check_output([str(t/'check'),str(form),str(out),*map(str,guard)],text=True))
   gz=gzip.compress(proof,6,mtime=0);filename=str(lo)+'-'+str(hi)+'.ptree.gz';(directory/filename).write_bytes(gz)
   r.update(proof_sha256=sha(proof),gzip_sha256=sha(gz),independent=verified,file=filename)
   if best is None or (r['window'],r['search']['operations'])<(best['window'],best['search']['operations']):best=r
  facts.append(r)
  (directory/'interval-census.json').write_text(json.dumps(facts,indent=2)+'\n')
  if best is not None:
   L=best['window'];offset=[x-best['lo'] for x in guard];images=set()
   for d in range(1,278):
    if d*(L-1)>277:break
    for b in range(1,279-d*(L-1)):
     images.add(tuple(sorted(b+d*x for x in offset)));images.add(tuple(sorted(b+d*(L-1-x) for x in offset)))
   assert tuple(sorted(guard)) in images
   (directory/'current-transfers.json').write_text(json.dumps(dict(best=best,supported_scope=offset,clause_count=len(images),all_positive_guards=[list(x) for x in sorted(images)]),indent=2)+'\n')
  print((lo,hi),ans['complete'],ans['visits'],flush=True)
 for lo,hi in [(57,276),(82,276),(102,276),(32,276),(15,276),(1,276),(57,278),(32,278)]:
  census(lo,hi,90001)
