from pathlib import Path
import hashlib,json,lzma,os,subprocess,sys,shutil,tempfile
from collections import Counter
import argparse
cli=argparse.ArgumentParser(description="Replay all strict N3 witnesses against two immutable historical open frontiers")
cli.add_argument("repository",type=Path);cli.add_argument("output",type=Path);args=cli.parse_args()
import endpoint_frontier as ep
from compile_hosted_cell import IndexedNodes
R=args.repository.resolve();H='d39c5dd8e373489e6b38a818a2fb452cfc035fb7'
def git(*args):return subprocess.check_output(['git','-C',str(R),*map(str,args)])
def blob(path,root=H):
 oid=git('rev-parse',root+':'+str(path)).decode().strip();b=git('cat-file','blob',oid)
 assert hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==oid
 return oid,b
def maps(d):return {p:n['mask'] for p,n in d.splits.items()},set(d),set(d.metadata['pending'])
def indexed(path,raw,temp):
 f=temp/(path+'.json')
 with lzma.LZMAFile(__import__('io').BytesIO(raw)) as s,f.open('wb') as dest:shutil.copyfileobj(s,dest)
 return IndexedNodes(f)
def walk(x,masks,allnodes,pending):
 p=''
 while p in masks:
  mask=masks[p];v=sum((2*((mask>>i)&1)-1)*x[i] for i in range(13));p+='1' if v>=0 else '0'
 assert (p in allnodes) ^ (p in pending)
 return p,'closed' if p in allnodes else 'open'
def dot(x,y):return sum(a*b for a,b in zip(x,y))
ed=((0,2),(0,3),(1,3),(1,4),(2,4),(0,5),(0,8),(1,5),(1,8),(2,6),(2,9),(3,6),(3,9),(4,7),(4,10),(5,6),(6,7),(7,8),(8,9),(9,10),(5,10),(5,11),(7,11),(9,11),(11,12),(6,12),(8,12),(10,12))
def original_path():return 'research/math-fleet/workers/w113/search/endpoint-cone-results/C00/node3.json.xz'
with tempfile.TemporaryDirectory() as td:
 t=Path(td);temp=t/'inputs';temp.mkdir();ep.load_inputs(temp);b=ep.read_base(temp,0)
 bm={p:n['mask'] for p,n in b['nodes'].items() if n['kind']=='split'};bn=set(b['nodes']);bp=set();oids={};sources={}
 for k in range(4):
  oid,data=blob(ep.state_file(0,k));d=indexed(f'shard{k}',data,t);m,ns,ps=maps(d)
  assert not (bn&ns) and not (bp&ps);assert d.metadata['roots_sha256']==ep.blank(b,k)['roots_sha256']
  bm.update(m);bn.update(ns);bp.update(ps);oids[k]=oid;d.close()
 todo=[''];seen=set()
 while todo:
  p=todo.pop();assert p not in seen;seen.add(p)
  if p in bm:todo.extend([p+'0',p+'1'])
 assert seen==bn|bp and not (bn&bp)
 oid,raw=blob('research/math-fleet/workers/w113/checks/N3-admissible-points-4310b160.json.xz');points=json.loads(lzma.decompress(raw));print(points.keys(),flush=True)
 old,raw=blob(original_path(),points['snapshot_commit']);assert old==points['git_blob'] and hashlib.sha256(raw).hexdigest()==points['source_sha256']
 old_tree=indexed('old',raw,t);om,on,op=maps(old_tree);orows=old_tree.metadata['base'];assert set(points['cases'])==op;old_tree.close()
 head_oid,raw=blob(original_path());cur=indexed('cur',raw,t);nm,nn,np=maps(cur);cur.close()
 counts=Counter();matches={}
 for path,point in points['cases'].items():
  x=point['point'];assert len(x)==13 and min(x)>=0 and type(sum(x)) is int and sum(x)>0
  assert all(dot(x,r)>0 if (j==4 or 13<=j<34 or 38<=j<45) else dot(x,r)>=0 for j,r in enumerate(orows))
  assert 50*sum(x[i]*x[j] for i,j in ed)>4*sum(x)**2
  a,ao=walk(x,om,on,op);assert path==a and ao=='open'
  b,bo=walk(x,bm,bn,bp);c,co=walk(x,nm,nn,np);assert c.startswith(path);counts[co+' / '+bo]+=1
  matches[path]=[c,co,b,bo]
 keys=sorted(counts);out=dict(broad_and_current_original=H,broad_blobs=oids,original_old_blob=old,original_latest_blob=head_oid,point_blob=oid,old_point_count=len(matches),counts=counts,
  current_broad_open=len(bp),current_original_open=len(np),distinct_joint_broad_paths=len({b for c,co,b,bo in matches.values() if co==bo=='open'}),distinct_joint_original_paths=len({c for c,co,b,bo in matches.values() if co==bo=='open'}),classifications=matches)
 f=args.output;f.parent.mkdir(parents=True,exist_ok=True);f.write_bytes(lzma.compress(json.dumps(out,sort_keys=True,separators=(',',':')).encode(),preset=3));print({k:v for k,v in out.items() if k!='classifications'},flush=True)
