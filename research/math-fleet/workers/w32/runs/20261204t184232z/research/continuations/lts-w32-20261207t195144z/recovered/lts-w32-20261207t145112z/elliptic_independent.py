"""Independent Python reconstruction; exact arithmetic, no Lean claim."""
from fractions import Fraction as F
from math import gcd, isqrt, prod
from itertools import combinations, product
import json
import sys
sys.set_int_max_str_digits(0)


def add(P,Q):
    if P is None: return Q
    if Q is None: return P
    x,y=P; u,v=Q
    if x==u and y==-v: return None
    m=(3*x*x-576)/(2*y) if P==Q else (v-y)/(u-x)
    z=m*m-x-u
    w=m*(x-z)-y
    assert w*w==z*z*z-576*z
    return z,w


def prime(p):
    return p>=2 and all(p%d for d in range(2,isqrt(p)+1))


def root(p):
    # Reconstruct chosen orientation, without the JS repeated-squaring routine.
    g=next(g for g in range(2,p) if pow(g,(p-1)//2,p)==p-1)
    ans=pow(g,(p-1)//4,p)
    assert ans*ans%p==p-1
    return ans


def merge(a,M,b,p):
    return a+M*((b-a)*pow(M,-1,p)%p),M*p


def run(k,r,P,B,start,extra):
    point=(F(25),F(35)); R=None
    for _ in range(2*k): R=add(R,point)
    D=R[0]+25
    xs=(0,1,5,7); phases=(0,1,1,1)
    hs=[F(0)]
    for i in xs[1:]:
        f=D-i*i
        h=F(isqrt(f.numerator),isqrt(f.denominator))
        assert h*h==f
        hs.append(h)
    q=hs[1].denominator
    assert all(h.denominator==q for h in hs[1:])
    h=[int(q*z) for z in hs]
    X=[20*2**j for j in range(P)]
    # Directly generate displacement labels from all actual pairs, sorted by
    # the stated source's iteration order only for deterministic CRT allocation.
    labels=[]
    for j in range(1,P):
        for l in range(j):
            seen=set()
            for i,u in product(range(4),repeat=2):
                diffs=sorted({v-w for v,w in product(range(r),repeat=2) if (v+phases[i]-w-phases[u])%2})
                for t in diffs:
                    z=(j,l,X[j]-X[l]+xs[i]-xs[u],h[i]-h[u]+q*t)
                    if z not in seen: labels.append(z);seen.add(z)
            assert len(seen)==13*r-6
    blocksize=len(labels)+1+extra
    blocks=[]
    for b in range(B):
        lo=start*10**b
        a=[]
        for p in range(lo+(1-lo)%4,2*lo,4):
            if q%p and prime(p): a.append(p)
            if len(a)==blocksize:break
        assert len(a)==blocksize
        blocks.append(a)
    C=prod(b[0] for b in blocks)
    assigned={z:[] for z in labels}
    for block in blocks:
        for i,p in enumerate(block[1:]):assigned[labels[i%len(labels)]].append(p)
    H=[0]
    def pts(count):
        A=[];B=[]
        for j,i,v in product(range(count),range(4),range(r)):
            x=q*C*(X[j]+xs[i]);y=H[j]+C*(h[i]+q*v)
            (A if (v+phases[i])%2==0 else B).append((x,y,j,i,v))
        return A,B
    def dist(a,b):return (a[0]-b[0])**2+(a[1]-b[1])**2
    A,Bb=pts(1)
    internal={dist(a,b) for a,b in product(A,Bb)}
    expected=len(internal)
    lifts=[]
    for j in range(1,P):
        a,m=(1,C) if j==1 else (0,1)
        for z in labels:
            jj,l,dx,dy=z
            if jj!=j:continue
            for p in assigned[z]:a,m=merge(a,m,H[l]-C*dy+root(p)*q*C*dx,p)
        step=0
        while True:
            H.append(a+step*m)
            A,Bb=pts(j+1)
            vals={dist(a,b) for a,b in product(A,Bb)}
            k1=expected+j*(13*r-6)
            if len(vals)==k1:expected=k1;break
            H.pop();step+=1
            assert step<10000
        lifts.append(step)
    A,Bb=pts(P)
    histogram={}
    for a,b in product(A,Bb):
        d=dist(a,b);assert d>0;histogram[d]=histogram.get(d,0)+1
    assert len(set((p[0],p[1]) for p in A+Bb))==len(A)+len(Bb)
    # No allocation/label information used in this full coverage recount.
    checks=0;used=set()
    for d,multiplicity in histogram.items():
        for block in blocks:
            hits={p for p in block if d%p==0}
            assert hits;used.update(hits);checks+=multiplicity
    assert used==set(sum(blocks,[]))
    assert gcd(*histogram)==1
    assert len(A)==len(Bb)==2*P*r
    triple=0
    for S,T in [(A,Bb),(Bb,A)]:
        for a in S:
            if a[3]!=0:continue
            d=[dist(a,b) for b in T if b[2]==a[2] and b[4]==a[4] and b[3]!=0]
            assert len(d)==3 and len(set(d))==1;triple+=1
    M=prod(sum(blocks,[]));height=max(z for p in A+Bb for z in p[:2]);power=0
    while height*10**(power+1)<M:power+=1
    return dict(multiple=2*k,r=r,P=P,B=B,n=len(A),internal=len(internal),palette=len(histogram),fullPairs=len(A)*len(Bb),coverage=checks,primesUsed=len(used),triples=triple,liftCounts=lifts,heightDigits=len(str(height)),periodDigits=len(str(M)),strictRatioPower=power,q=str(q),h=list(map(str,h)),C=str(C),H=list(map(str,H)))

if __name__=='__main__':
    scopes=[(1,4,3,3,10000,3),(2,6,3,4,10000,5),(9,4,3,5,10000,7),(3,8,4,3,20000,3)]
    print(json.dumps([run(*s) for s in scopes],indent=2))
