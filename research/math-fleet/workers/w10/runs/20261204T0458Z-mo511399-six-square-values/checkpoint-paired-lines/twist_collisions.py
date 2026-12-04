"""Exact Q(t) squareclass clusters for positive-slope affine sections on the Vieta family."""
from collections import defaultdict,Counter
from fractions import Fraction as Q
from functools import cache
from itertools import combinations
from math import gcd,isqrt
from pathlib import Path
import json,sys,time,resource
def mul(a,b):
    r=[0]*(len(a)+len(b)-1)
    for i,z in enumerate(a):
        for j,w in enumerate(b):r[i+j]+=z*w
    return r
def divide(p,a,b):
    # Exact Gauss-lemma division by a*x+b, with a positive and gcd(a,b)=1.
    q=[0]*(len(p)-1);r=p.copy()
    for i in range(len(q)-1,-1,-1):
        if r[i+1]%a:return None
        q[i]=r[i+1]//a;r[i]-=b*q[i]
    return q if r[0]==0 else None
@cache
def sf(k):
    out=1;p=2
    while p*p<=k:
        if k%p==0:
            flip=1
            while k%p==0:k//=p;flip=-flip
            if flip<0:out*=p
        p+=1 if p==2 else 2
    return out*k
def squareclass(u,v,d):
    L=[v+d,u];Q2=[d,v,u];R=[v+d,u-2*v,v-2*u,u]
    p=mul(mul(L,Q2),R);g=gcd(*p);p=[z//g for z in p]
    if u==d and v==-3*d:return (1,1)
    possible=set()
    if v*v==4*u*d:possible.add(Q(-v,2*u))
    if 4*(u+v)**3+27*u*u*d==0:possible.add(1-Q(2*(u+v),3*u))
    if u+v+d==0:possible.add(Q(1))
    if v+d==0:possible.add(Q(0))
    if 2*u+v+d==0:possible.add(Q(2))
    for x in possible:
        c=0
        while len(p)>1:
            w=divide(p,x.denominator,-x.numerator)
            if w is None:break
            p=w;c+=1
        if c%2:p=mul(p,[-x.numerator,x.denominator])
    return (sf(u*d),*p)
def evalp(x,b):return Q(x[0]*b+x[1],x[2])
def valid_pair(a,b):
    # x(u)=(u*t+v)/d can be integer for t only if gcd(u,d)|v.
    # Cleared candidates have gcd(u,v,d)=1, hence gcd(u,d)=1.
    if gcd(a[0],a[2])!=1 or gcd(b[0],b[2])!=1:return False
    r1=(-a[1]*pow(a[0],-1,a[2]))%a[2] if a[2]>1 else 0
    r2=(-b[1]*pow(b[0],-1,b[2]))%b[2] if b[2]>1 else 0
    return (r1-r2)%gcd(a[2],b[2])==0
def main():
    h=int(sys.argv[1]);r=int(sys.argv[2]);resource.setrlimit(resource.RLIMIT_CPU,(148,155))
    labels={};matches=defaultdict(list);count=0
    for d in range(1,h+1):
        for u in range(1,h+1):
            if gcd(u,d)!=1:continue
            for v in range(-r,r+1):
                count+=1;f=(u,v,d);key=squareclass(*f)
                first=labels.get(key)
                if first is None:labels[key]=f
                else:
                    if not matches[key]:matches[key].append(first)
                    matches[key].append(f)
    answer=[]
    for key,fs in matches.items():
        ok=[(a,b) for a,b in combinations(fs,2)if valid_pair(a,b)]
        if ok:answer.append({'twist_leading_class':key[0],'primitive_odd_polynomial':key[1:],'inputs':fs,'compatible_pairs':ok})
    dest=Path(__file__).with_name(f'twist-collisions-{h}-{r}.json')
    data={'u_d_max':h,'intercept_numerator_abs_max':r,'inputs':count,'distinct_squareclasses':len(labels),'multiple_classes':len(matches),'compatible_classes':len(answer),'histogram':dict(Counter(len(x['inputs']) for x in answer)),'classes':answer}
    dest.write_text(json.dumps(data,separators=(',',':'))+'\n')
    print({k:v for k,v in data.items()if k!='classes'},'bytes',dest.stat().st_size)
if __name__=='__main__':main()
