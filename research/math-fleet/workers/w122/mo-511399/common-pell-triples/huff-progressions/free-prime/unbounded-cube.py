import math,json,sys
from collections import defaultdict,Counter
from fractions import Fraction as F
from itertools import combinations

def ordq(x,q):
    assert x>0
    n=0
    while x%q==0:n+=1;x//=q
    return n

def powerindex(x,q):
    if x<=0 or x.denominator!=1:return None
    n=ordq(x.numerator,q)
    return n if q**n==x else None

def prime(n):return n>=2 and all(n%j for j in range(2,math.isqrt(n)+1))
def ok(P,a,c):
    a,c=abs(a),abs(c);u,v=P
    if a and c:return u+a==v+c
    if a:return v>=u+a
    if c:return u>=v+c
    return True

def norm(R,S):return R*(S-1)**2/(S*(R+1)**2)
def stripped(v,q):
    return ordq(abs(v.numerator),q)-ordq(v.denominator,q)
def square(v):
    a,b=math.isqrt(v.numerator),math.isqrt(v.denominator)
    return F(a,b) if a*a==v.numerator and b*b==v.denominator else None

def at(p,q,a):
    h=p**a;m=0
    while q**m<4*h:m+=1
    sp=F(p);sq=F(q);short=large=divisions=0;maxlow=0;survivors=[]
    for t in range(a,2*a+1):
      for P in ([(a,a)] if t==a else [(a,t),(t,a)]):
        pairs=[(i,j) for i in range(-a,a+1) for j in range(-a,a+1) if (i-P[0])%2==0 and (j-P[1])%2==0 and ok(P,i,j)]
        counts=Counter();active=set()
        for i,j in pairs:
          for B in range(6*m+1):
            if B==0 and i<=0:continue
            R=sq**B*sp**i
            cr=0 if B else stripped(R+1,q)
            for D in range(6*m+1 if B<m else m):
              if D==0 and j<=0:continue
              S=sq**D*sp**j
              cs=0 if D else stripped(abs(S-1),q)
              C=D-B-2*(cs-cr)
              if abs(C)>3*m:continue
              key=(norm(R,S),C,B%2,D%2)
              counts[key]+=1;short+=1
        maxlow=max(maxlow,max(counts.values(),default=0))
        for key,count in counts.items():
            if count>=5:active.add((key,count))
        for neg in (False,True):
          lines=defaultdict(list)
          for i,j in pairs:
            small,big=(j,i) if neg else (i,j)
            for z in range(m):
              if z==0 and small<=0:continue
              R=sq**z*sp**small
              w=0 if z else stripped(abs(R-1) if neg else (R+1),q)
              A=sq**(z-2*w)*sp**big
              b0=sq**(z-w)*sp**((small+big)//2)/(abs(R-1) if neg else (R+1))
              b1=b0/A*(1 if neg else -1)
              lines[z%2].append((b0,b1,z,small,big))
          for parity,ls in lines.items():
            hits=defaultdict(set)
            for v,u in combinations(ls,2):
              if v[0]==u[0]:
                assert v[1]!=u[1]
                continue
              divisions+=1;E=(v[1]-u[1])/(u[0]-v[0]);k=powerindex(E,q)
              if k is None or k<=3*m:continue
              w=v[0]+v[1]/E;hits[(E,k,w)].update((v,u))
            for (E,k,w),points in hits.items():
              maxlow=max(maxlow,len(points));large+=1
              if len(points)<5:continue
              rad=((P[0]+P[1])%2)
              lam2=F(E)*sp**rad*w*w
              if neg:lam2=1/lam2
              C=-k if neg else k
              par=(parity+k)%2 if neg else parity
              active.add(((lam2,C,par,(par+C)%2),len(points)))
        for (lam2,C,bpar,dpar),count in active:
            full=count;extra=[]
            for i,j in pairs:
              z=square(lam2*sq**(-C)*sp**(i-j))
              if z is None or z>=1:continue
              E=(sq**(-C)*sp**(-j)+z*sp**(-i))/(1-z);B=powerindex(E,q)
              if B is None or B<m or B+C<m or B%2!=bpar or (B+C)%2!=dpar:continue
              assert norm(sq**B*sp**i,sq**(B+C)*sp**j)==lam2
              extra.append([i,B,j,B+C])
            full+=len(extra)
            if full>=6:survivors.append([P,str(lam2),C,count,extra])
    return {'p':p,'q':q,'a':a,'cutoff':m,'short_rows':short,'line_pairs':divisions,'large_intersections':large,'max_low':maxlow,'six':survivors}

if __name__=='__main__':
    p,a=map(int,sys.argv[1:3]);assert prime(p)
    limit=(4 if p==2 else 2)*p**a
    lo=int(sys.argv[3]) if len(sys.argv)>3 else 2
    hi=int(sys.argv[4]) if len(sys.argv)>4 else limit
    for q in range(max(lo,2),min(limit,hi)+1):
        if q!=p and prime(q):print(json.dumps(at(p,q,a),separators=(',',':')),flush=True)
