import sys,subprocess,lzma,tempfile,shutil,hashlib,json
from collections import Counter
from pathlib import Path
from functools import lru_cache
import argparse
parser=argparse.ArgumentParser(description="Replay two authentic producer states through adaptive disjoint ownership")
parser.add_argument("repository",type=Path)
parser.add_argument("output",type=Path)
args=parser.parse_args()
import endpoint_frontier as ep,endpoint_c00_successor as su,endpoint_cone_arithmetic as ar
from compile_hosted_cell import IndexedNodes
for n in ('margin','endpoint_matrix'):setattr(ar,n,lru_cache(128)(getattr(ar,n).__wrapped__))
r=args.repository.resolve();A='d39c5dd8e373489e6b38a818a2fb452cfc035fb7';B='a38e0571b40c5569cb5d6ffd22c9a4f5fea37029';sha='3'*64
def git(*a):return subprocess.check_output(['git','-C',r,*map(str,a)]).decode().strip()
def mapped(t,h):
 oid=git('rev-parse',h+':'+str(ep.state_file(0,3)));f=t/(h+'.json')
 q=subprocess.Popen(['git','-C',r,'cat-file','blob',oid],stdout=subprocess.PIPE)
 with lzma.LZMAFile(q.stdout) as src,f.open('wb') as dest:shutil.copyfileobj(src,dest,1<<18)
 q.stdout.close();assert q.wait()==0
 return oid,IndexedNodes(f)
with tempfile.TemporaryDirectory() as t:
 t=Path(t);ep.load_inputs(t);b=ep.read_base(t,0)
 ao,a=mapped(t,A);bo,c=mapped(t,B)
 assert all(p in c.offsets and a[p]==c[p] for p in a)
 prior={i:{'pending':[],'nodes':{},'retries':{}} for i in range(3)};prior[3]=dict(a.metadata,nodes=a.splits)
 slots=su.allocation(prior);assert len(slots)==24 and all(x[0]==3 for x in slots)
 owners={};cs={};reg={}
 for old,part,sub,width in slots:
  dst=su.empty(prior,sha,old,part,sub,width);roots=dst['pending'];assert set(roots).isdisjoint(owners)
  for p in roots:owners[p]=(part,sub)
  dst['pending']=[];dst['retries']={};cs[part,sub]=dst;reg[part]=width
 assert set(owners)==set(a.metadata['pending'])
 def owner(p):return next(owners[p[:i]] for i in range(len(p)+1) if p[:i] in owners)
 delta=set(c.offsets)-set(a.offsets)
 for p in delta:cs[owner(p)]['nodes'][p]=c[p]
 for p in c.metadata['pending']:cs[owner(p)]['pending'].append(p)
 for p,n in c.metadata['retries'].items():cs[owner(p)]['retries'][p]=n
 covered=set();opennew=set();policies=0;newleaves=0
 for part,width in reg.items():
  ss=[cs[part,sub] for sub in range(width)]
  pr=su.stitch(b,prior,sha,3,part,ss);report=su.verify_slice(b,prior,sha,3,part,pr)
  assert covered.isdisjoint(pr['nodes']) and opennew.isdisjoint(pr['pending'])
  covered.update(pr['nodes']);opennew.update(pr['pending']);policies+=report['verified_policies'];newleaves+=report['new_closed_leaves']
  stale=list(ss);stale[0]=None
  assert su.stitch(b,prior,sha,3,part,stale,pr)['nodes']==pr['nodes']
  swapped=[ss[1],ss[0],*ss[2:]]
  try:su.stitch(b,prior,sha,3,part,swapped)
  except ValueError:pass
  else:raise AssertionError('foreign stride accepted')
 assert covered==delta and opennew==set(c.metadata['pending'])
 out=dict(role="Exact historical replay, independent of the deferred terminal transfer",source=A,source_blob=ao,after=B,after_blob=bo,old_nodes_preserved=len(a),old_open=len(owners),actual_disjoint_runners=len(slots),canonical_files=len(reg),new_nodes=len(covered),verified_new_leaves=newleaves,verified_new_policies=policies,new_open=len(opennew),foreign_offsets_rejected=len(reg),resume_projection_preserved=len(reg),widths=reg)
 print(json.dumps(out),flush=True)
 f=args.output;f.parent.mkdir(parents=True,exist_ok=True);f.write_text(json.dumps(out,indent=2,sort_keys=True)+'\n')
 a.close();c.close()
