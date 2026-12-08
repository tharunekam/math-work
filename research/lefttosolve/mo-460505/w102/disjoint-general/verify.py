from math import isqrt

def bounds(a,b,c): # a x²+b x+c<=0
 D=b*b-4*a*c
 if D<0:return (1,0)
 q=isqrt(D)
 lo=(-b-q+2*a-1)//(2*a)
 hi=(-b+q)//(2*a)
 return lo,hi

def ranges(k):
 N=k+1; h=(k-1)**2;d=k*h;C=k*(k-1)
 l,u=bounds(N*N,-d*(N+1)**2+C*N,d*h*(N+1)**2)
 l=max(l,C);u=min(u,d*(k+2)//(k+1))
 l2,u2=bounds(1,-d,d*h)
 return [(a,b) for a,b in [(l,min(u,l2-1)),(max(l,u2+1),u)] if a<=b] if l2<=u2 else [(l,u)] if l<=u else []
from collections import Counter
import sys
K=int(sys.argv[1]) if len(sys.argv)>1 else 500
counts=Counter(); roots=[]
mods=(64,9,5,7,11,13)
sq={q:{i*i%q for i in range(q)} for q in mods}
for k in range(5,K+1):
 N=k+1;h=(k-1)**2;d=k*h;C=k*(k-1)
 good={q:{j for j in range(q) if k*j*(4*j*j+(-8*k*k+13*k-4)*j+4*k*(k-1)**3)%q in sq[q]} for q in mods}
 rs=[0];mod=1
 for q in mods[:4]:
  rs=[r+mod*i for r in rs for i in range(q) if (r+mod*i)%q in good[q]];mod*=q
 for l,u in ranges(k):
  counts['interval_points']+=u-l+1
  for res in rs:
   for j in range(l+(res-l)%mod,u+1,mod):
    if j%11 not in good[11] or j%13 not in good[13]:continue
    counts['modular_survivors']+=1
    a=d*(j-h);b=2*a-j*C;D=j*j-a
    assert D>0 and D*N*N<=b*N+a
    delta=b*b+4*D*a;z=isqrt(delta)
    if z*z!=delta:continue
    counts['square_discriminants']+=1
    if (b+z)%(2*D):continue
    n=(b+z)//(2*D)
    assert n>=N and D*n*n==b*n+a
    counts['integer_n']+=1
    if n*j%C:continue
    t=1+n*j//C;m=(k-1)*n+k;s=n+1
    assert k*n*t*t+k*(1-m*s)*t+(k-1)*m*s*s==0
    roots.append((k,n,t))
 if k%100==0:print(k,dict(counts),flush=True)
print('K=',K,'counts=',dict(counts),'roots=',roots,flush=True)
