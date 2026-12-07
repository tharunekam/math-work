import json,math,sys
from collections import defaultdict,Counter
from fractions import Fraction as F
from itertools import combinations
from importlib.util import module_from_spec,spec_from_file_location
from pathlib import Path
spec=spec_from_file_location("prime_fiber",Path(__file__).with_name("unbounded-cube.py"))
mod=module_from_spec(spec);spec.loader.exec_module(mod)
ordq,powerindex,prime,norm,stripped,square=mod.ordq,mod.powerindex,mod.prime,mod.norm,mod.stripped,mod.square

def domains(H):
    bucket=defaultdict(dict)
    for u in range(1,H+1):
        if H%u:continue
        for v in range(1,H//u+1):
            if H%(u*v) or math.gcd(u,v)!=1:continue
            n=u*v;k=n
            for t in range(1,1+math.isqrt(n)):
                if n%(t*t)==0:k=n//(t*t)
            x=F(u,v);r=square(x/k);assert r*r*k==x
            bucket[k][x]=r
    return bucket

def cutoff(H,buckets):
    threshold=H+1
    for xx in buckets.values():
      for yy in buckets.values():
        slopes=sorted({v/u for u in xx.values() for v in yy.values()})
        for a,b in zip(slopes,slopes[1:]):
          bound=H*(a+b)/(b-a)
          threshold=max(threshold,math.ceil(bound))
    return threshold

def run(H,q,lb,buckets):
    m=1
    while q**m<=lb:m+=1
    sq=F(q);countShort=intersections=maxlow=0;extra=[]
    pp=[sq**j for j in range(6*m+1)]
    for ka,xa in buckets.items():
      for kb,yb in buckets.items():
        counts=Counter();active=set()
        for xi in xa:
          for eta in yb:
            for B in range(6*m+1):
              if B==0 and xi<=1:continue
              R=pp[B]*xi;cr=0 if B else stripped(R+1,q)
              for D in range(6*m+1 if B<m else m):
                if D==0 and eta<=1:continue
                S=pp[D]*eta;cs=0 if D else stripped(abs(S-1),q)
                C=D-B-2*(cs-cr)
                if abs(C)>3*m:continue
                counts[norm(R,S),C,B%2,D%2]+=1;countShort+=1
        maxlow=max(maxlow,max(counts.values(),default=0))
        active.update((k,v) for k,v in counts.items() if v>=5)
        for neg in (False,True):
          lines=defaultdict(list)
          left,right=(yb,xa) if neg else (xa,yb)
          for x,ux in left.items():
           for y,vy in right.items():
            for z in range(m):
              if z==0 and x<=1:continue
              R=pp[z]*x;w=0 if z else stripped(abs(R-1) if neg else (R+1),q)
              A=sq**(z-2*w)*y
              b0=sq**(z-w)*ux*vy/(abs(R-1) if neg else (R+1))
              lines[z%2].append((b0,b0/A*(1 if neg else -1),z,x,y))
          for par,ls in lines.items():
            hits=defaultdict(set)
            for x,y in combinations(ls,2):
              if x[0]==y[0]:
                assert x[1]!=y[1];continue
              intersections+=1;E=(x[1]-y[1])/(y[0]-x[0]);C=powerindex(E,q)
              if C is None or C<=3*m:continue
              hits[E,C,x[0]+x[1]/E].update((x,y))
            for (E,j,w),points in hits.items():
              maxlow=max(maxlow,len(points))
              if len(points)<5:continue
              l=E*ka*kb*w*w
              C=-j if neg else j
              bp=(par+j)%2 if neg else par
              active.add(((1/l if neg else l,C,bp,(bp+C)%2),len(points)))
        for (lam,C,bp,dp),count in active:
          tail=[]
          for x in xa:
           for y in yb:
            z=square(lam*sq**(-C)*x/y)
            if z is None or z>=1:continue
            E=(sq**(-C)/y+z/x)/(1-z);B=powerindex(E,q)
            if B is None or B<m or B+C<m or B%2!=bp or (B+C)%2!=dp:continue
            assert norm(sq**B*x,sq**(B+C)*y)==lam
            tail.append([str(x),B,str(y),B+C])
          assert len(tail)<=1
          if count+len(tail)>=6:extra.append([ka,kb,str(lam),C,count,tail])
    return [q,m,countShort,intersections,maxlow,extra]

if __name__=='__main__':
    H=int(sys.argv[1]);b=domains(H);tau=sum(H%d==0 for d in range(1,H+1));assert tau<=9
    bound=cutoff(H,b);print(json.dumps({'H':H,'large_q_threshold':bound,'divisors':tau,'buckets':list(sorted(b))}),flush=True)
    for q in range(2,bound+1):
      if H%q and prime(q):print(json.dumps(run(H,q,bound,b),separators=(',',':')),flush=True)
