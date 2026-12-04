from fractions import Fraction as F
from pathlib import Path
import sys,json
from perp_point_verify import add,mul,here,rc
from weighted_completion_verify import verify
from functools import lru_cache
def main(file,log):
 rows=[tuple(F(int(t[2*i]),int(t[2*i+1])) for i in range(2)) for t in (l.split() for l in Path(file).read_text().splitlines()[1:])]
 @lru_cache(200)
 def compute(i,j,k):
  def raw(a,b):s=a*a+a*b+b*b;return 12*s,36*(a+b)*s
  a,b=rows[i];c,d=rows[j];g=c**3-a**3
  A,B=raw(c,a),raw(d,b)
  m,n=((2,0),(0,2),(1,1),(1,-1))[k//2];Q=add(mul(A,m),mul(B,n))
  if Q is None:return None
  x,y=Q;y=y if k%2==0 else -y
  l,u=(y-36*g)/(6*x),(y+36*g)/(6*x);assert u**3-l**3==g
  return l,u,l**3-a**3
 ct=[0]*4
 for s in (here/log).read_text().splitlines():
  if not s.strip():continue
  i,j,k,r,m=map(int,s.split());v=compute(i,j,k);w=compute(i,r,m);ct[0]+=1
  if v is None or w is None or v[2]!=w[2]:continue
  ct[1]+=1;assert v[0]==w[0]
  root=[[*rows[i],v[0]],[*rows[j],v[1]],[*rows[r],w[1]]]
  if min(sum(root,[]))<=0 or len(set(sum(root,[])))!=9:continue
  ct[2]+=1;data={'kind':'additive_roots','roots':[[str(a) for a in l] for l in root]}
  print('full witness',verify(data),flush=True);(here/'verified_witness.json').write_text(json.dumps(data)+'\n');ct[3]+=1
 print('local matches, exact shifts, positive distinct, verified',ct)
if __name__=='__main__':main(*sys.argv[1:])
