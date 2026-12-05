"""Rebuild and validate every 257 search node from its child arity alone."""
from fixed_replay import BASE
from durable_sharp_v9_residue import Model
from quantized_cutoff_exact import round_cutoff
import hashlib,json
def main():
 p=BASE/'result/ranks.bin';ds=p.read_bytes();report=json.loads((BASE/'result/rank-encoding.json').read_bytes())
 index=nodes=maxdepth=0;trace=hashlib.sha256()
 def bit():
  nonlocal index
  assert index<report['bits'];b=(ds[index//8]>>(index%8))&1;index+=1;return b
 def count():
  if not bit():return 0
  if not bit():return 1
  if not bit():return 2
  s=0
  while not bit():s+=1
  d=1
  for _ in range(s):d=2*d+bit()
  assert d>1
  return d+1
 m=Model('fermat257',(BASE/'generator/SevenArith.snapshot.lean').read_text(),2**21,7,16,8,False,True,mersenne_odd_tail=True)
 def unfold(x,n,depth):
  nonlocal nodes,maxdepth
  k=count();params=m.params(x);s,z,o,_=params;low=max(5,n);h=low
  def accepted(q):return m.sharp(x,params,q,16*q)
  def kids(q):
   return [p for p in m.range_candidates(x,o,s,n,q) if not m.skip(p,x,s,z)]
  if k==0 and accepted(low):bound=low
  else:
   while not m.rough(params,h):h*=2
   h=round_cutoff(n,h,8);cs=kids(h);assert k<=len(cs)
   bound=cs[k] if k<len(cs) else h
  cs=kids(bound);assert accepted(bound) and len(cs)==k
  trace.update((json.dumps([n,x,cs],separators=(',',':'))+'\n').encode());nodes+=1;maxdepth=max(maxdepth,depth)
  for p in cs:unfold([p]+x,p+1,depth+1)
 unfold([11,43,257,23,137,547],3,1)
 assert nodes==105041 and index==report['bits']
 print(json.dumps({'status':'PASS_INDEPENDENT_RANK_ONLY_RECONSTRUCTION','nodes':nodes,'depth':maxdepth,'edge_tree_sha256':trace.hexdigest(),'rank_sha256':hashlib.sha256(ds).hexdigest(),'kerneled':False},indent=2))
if __name__=='__main__':main()
