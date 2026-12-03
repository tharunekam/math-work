"""Independent 1/3 pair redistributions followed by a pure majorization transport."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'structural'))
from transport import *
from fractions import Fraction as F
def diffuse(n,prob):
 A=left_measure(n); B=right_measure(n); Y=defaultdict(F)
 for p,w in B.items():
  c=Counter(p); g=min(c[1],c[3])
  for h in range(g+1):
   prob_h=comb(g,h)*prob**h*(1-prob)**(g-h)
   if not prob_h:continue
   for j in range(h+1):
    counts=c.copy()
    counts[1]-=h;counts[3]-=h;counts[2]+=2*(h-j)
    counts[0]+=j;counts[4]+=j
    v=tuple(k for k in sorted(counts,reverse=True) for _ in range(counts[k]))
    Y[v]+=w*prob_h*F(comb(h,j),2**h)
 assert sum(Y.values())==1
 return A,Y
def test(n,prob):
 A,Y=diffuse(n,prob);C=lambda p:tuple(sum(max(j-i,0) for i in p) for j in (1,2,3))
 th=[C(p) for p in Y];bg=defaultdict(F)
 for p,v in A.items():
  x=C(p)
  mask=sum(1<<k for k,w in enumerate(th) if all(a>=b for a,b in zip(x,w)))
  bg[mask]+=v
 denom=lcm(*(f.denominator for f in [*Y.values(),*bg.values()]))
 M=len(Y);N=len(bg);src=M+N;sink=src+1;net=Dinic(sink+1)
 for j,v in enumerate(Y.values()):net.add(src,j,int(v*denom))
 for j,(mask,v) in enumerate(bg.items(),M):
  net.add(j,sink,int(v*denom))
  for k in range(M):
   if mask>>k&1:net.add(k,j,denom)
 f=net.flow(src,sink,denom)
 return F(denom-f,denom)
if __name__=='__main__':
 for n in map(int,sys.argv[1:]):
  print(n,[(str(p),float(test(n,p))) for p in [F(0),F(1,16),F(1,8),F(1,4),F(1,3),F(3,8),F(1,2)]],flush=True)
