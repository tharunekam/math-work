"""Test the 4×6 ownership rule on two real, immutable hosted C00 snapshots."""
from pathlib import Path
import hashlib,io,json,lzma,subprocess,sys,tempfile
from merge_c00_successors import SCOPE,IndexedNodes,canon,inventory,sha,object_sha
class Partial:
 def __init__(self,idx,keys,pending):
  self.idx=idx;self.offsets={p:idx.offsets[p] for p in keys};self.splits={p:idx.splits[p] for p in keys if p in idx.splits};self.metadata={'pending':pending,'retries':{}}
 def __len__(self):return len(self.offsets)
def check(repo,before,after):
 def get(ref,file):return subprocess.check_output(['git','-C',str(repo),'show',ref+':'+SCOPE+file])
 with tempfile.TemporaryDirectory() as td:
  td=Path(td);reports=[];rejected=0
  for old in range(4):
   f=f'endpoint-results/cell00-shard{old}.json.xz';snap=[];oids=[]
   for n,ref in enumerate((before,after)):
    z=get(ref,f);oids.append(object_sha(z));p=td/f'{n}.json';p.write_bytes(lzma.decompress(z));snap.append(IndexedNodes(p))
   first,last=snap;assert first.offsets.keys()<=last.offsets.keys();assert all(first[p]==last[p] for p in first);q=first.metadata['pending'];owners={p:i%6 for i,p in enumerate(q)};newpaths=sorted(last.offsets.keys()-first.offsets.keys());newparts=[[] for _ in range(6)];pending=[[] for _ in range(6)]
   def group(path):
    roots=[path[:i] for i in range(len(path)+1) if path[:i] in owners];assert len(roots)==1;return owners[roots[0]]
   for p in newpaths:newparts[group(p)].append(p)
   for p in last.metadata['pending']:pending[group(p)].append(p)
   for j in range(6):inventory(Partial(last,newparts[j],pending[j]),q[j::6])
   if newpaths:
    k=group(newpaths[0]);wrong=(k+1)%6
    try:inventory(Partial(last,newparts[wrong]+[newpaths[0]],pending[wrong]),q[wrong::6])
    except AssertionError:rejected+=1
    else:raise AssertionError('accepted a foreign authenticated proof path')
   assert set(p for group0 in newparts for p in group0)==set(newpaths) and len(newpaths)==sum(map(len,newparts));reports.append({'old':old,'prior_blob':oids[0],'later_blob':oids[1],'preserved_nodes':len(first),'new_nodes':len(newpaths),'six_child_counts':list(map(len,newparts)),'remaining':len(last.metadata['pending'])});first.close();last.close()
  return {'before':before,'after':after,'preserved_nodes':sum(r['preserved_nodes'] for r in reports),'new_nodes':sum(r['new_nodes'] for r in reports),'disjoint_successors_checked':24,'foreign_path_rejections':rejected,'all_prior_nodes_identical':True,'producers':reports}
if __name__=='__main__':
 r=check(Path(sys.argv[1]),sys.argv[2],sys.argv[3]);Path(sys.argv[4]).write_text(json.dumps(r,indent=2)+'\n');print(json.dumps({k:v for k,v in r.items() if k!='producers'}),flush=True)
