"""Independent exact reconstruction: integer-lattice reduction rather than Gaussian Euclid.
Python 3 standard library only. This is research verification, not a Lean checker.
"""
import math, json, itertools
from collections import Counter, defaultdict
from functools import reduce

SCOPES=[(1,6,[1000,10000,100000]),(2,8,[2000,20000,200000]),(3,10,[3000,30000,300000]),(4,8,[5000,50000,500000]),(5,4,[5000,50000,500000,1000000])]
FPM=(1<<127)-1

def sieve(n):
    s=bytearray(b'\1')*(n+1); s[:2]=b'\0\0'
    for p in range(2,math.isqrt(n)+1):
        if s[p]: s[p*p::p]=b'\0'*((n-p*p)//p+1)
    return s

def norm(a):return sum(x*x for x in a)
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def mul(a,b):return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def sub(a,b):return tuple(x-y for x,y in zip(a,b))
def scale(a,k):return tuple(k*x for x in a)
def add(a,b):return tuple(x+y for x,y in zip(a,b))
def nearest(a,b):return (2*a+b)//(2*b)
def root(p):
    for x in range(2,p):
        s=pow(x,(p-1)//4,p)
        if s*s%p==p-1:return s
    raise AssertionError(p)

def crt(residues, primes):
    P=math.prod(primes)
    return sum(a*(P//p)*pow(P//p,-1,p) for a,p in zip(residues,primes))%P

def reduce_lattice(P,S):
    # Gauss reduction in the lattice U+S V=0 mod P.
    a,b=(P,0),(-S,1)
    while True:
        if norm(a)>norm(b):a,b=b,a
        c=nearest(dot(a,b),norm(a))
        if c==0:break
        b=sub(b,scale(a,c))
    assert norm(a)==norm(b)==P and dot(a,b)==0
    assert abs(a[0]*b[1]-a[1]*b[0])==P
    assert all((v[0]+S*v[1])%P==0 for v in (a,b))
    return a,b

def reconstruction():
    prime=sieve(2*max(x for _,_,starts in SCOPES for x in starts))
    out=[]
    for k,r,starts in SCOPES:
        m=2**k; n=(m+1)*r//2
        blocks=[[p for p in range(x,2*x) if p%4==1 and prime[p]] for x in starts]
        reserved=[ps[0] for ps in blocks]; q=math.prod(reserved)
        factors=[(1+q*10**(j+1),q) for j in range(k)]
        w=[reduce(mul,((a,b if e>>j&1 else -b) for j,(a,b) in enumerate(factors)),(1,0)) for e in range(m)]
        W=math.prod(norm(a) for a in factors)
        assert all(norm(z)==W and z[0]%q==1 and z[1]%q==0 for z in w)
        labels=list(itertools.product(range(m),range(2-r,r-1,2)))
        alloc=[]
        for ps in blocks:
            sel=[p for p in ps[1:] if W%p][:len(labels)+4]
            assert len(sel)==len(labels)+4
            alloc.append([(p,*labels[l%len(labels)],root(p)) for l,p in enumerate(sel)])
        allp=[p for block in alloc for p,_,_,_ in block]; P=math.prod(allp)
        S=crt([s for block in alloc for _,_,_,s in block],allp)
        residue=[]
        for block in alloc:
            for p,e,t,s in block:
                wval=(w[e][0]+s*w[e][1])%p
                desired=-s*q*t*pow(wval,-1,p)%p
                residue.append((desired-s)*pow(q,-1,p)%p)
        A=crt(residue,allp)
        assert (S*S+1)%P==0
        a,b=reduce_lattice(P,S); L=math.isqrt(P-1)+1
        target=(10*L-A,10*L)
        uv=add((A,0),add(scale(a,nearest(dot(target,a),P)),scale(b,nearest(dot(target,b),P))))
        z0=add((0,1),scale(uv,q)); z=[mul(z0,v) for v in w]; D0=norm(z[0]); M=q*P
        assert all(v[0]>0 and v[1]>0 and v[0]%q==0 and v[1]%q==1 and norm(v)==D0 for v in z)
        assert len({v[0] for v in z})==m
        Apts=[];Bpts=[]
        for e,v in enumerate([(0,0)]+z):
            for l in range(r):
                (Bpts if (l+(e!=0))%2 else Apts).append((v[0],v[1]+q*l,e-1,l))
        assert len(Apts)==len(Bpts)==n and len({v[:2] for v in Apts+Bpts})==2*n
        hist=Counter(); ct=set(); same=0; pc=0; g=0
        label_primes=[{(e,t):p for p,e,t,s in reversed(block)} for block in alloc]
        for a1,b1 in itertools.product(Apts,Bpts):
            # Independent distance computation by dot-product polarization.
            va,vb=a1[:2],b1[:2]; d=norm(va)+norm(vb)-2*dot(va,vb)
            assert d>0
            hist[d]+=1; g=math.gcd(g,d)
            if (a1[2]==-1)==(b1[2]==-1):
                assert all(d%p==0 for p in reserved);pc+=len(reserved)
            else:
                c,f=(a1,b1) if a1[2]==-1 else (b1,a1)
                t=f[3]-c[3]; ct.add(d)
                if t==0: assert d==D0; same+=1
                assert all(d%block[(f[2],t)]==0 for block in label_primes);pc+=len(label_primes)
        for block in alloc:
            for p,e,t,s in block:
                assert norm(add(z[e],(0,q*t)))%p==0
        assert g==1 and len(ct)==1+m*(r-2) and same==m*r
        H=max(abs(c) for v in Apts+Bpts for c in v[:2]); rp=0
        while H*10**(rp+1)<M:rp+=1
        fingerprint=[str(sum(hist)%FPM),str(sum(x*x for x in hist)%FPM),str(sum(x*y for x,y in hist.items())%FPM)]
        out.append(dict(k=k,r=r,n=n,m=m,q=str(q),pairs=n*n,fullPalette=len(hist),centralTargetPalette=len(ct),pinnedSameRowPairs=same,pairBlockChecks=pc,allocated=len(allp),primitive=str(g),maxMultiplicity=max(hist.values()),periodDigits=len(str(M)),heightDigits=len(str(H)),ratioPower=rp,fingerprint=fingerprint))
    return out

def shell_audit():
    results=[]; witnesses=[]
    for q in range(1,29):
        Q=q//math.gcd(q,2); groups=defaultdict(list); R=25
        for x in range(1,21):
            for a in range(1,20*q+1):
                if math.gcd(a,q)==1:groups[q*q*x*x+a*a].append((x,a))
        count=labels=collisions=nontrivial=primepowerchecks=0; sharp=None
        pps=[]
        for p in range(3,Q+1,2):
            if Q%p==0 and all(p%d for d in range(2,math.isqrt(p)+1)):
                P=p
                while Q%(P*p)==0:P*=p
                if P*P>2*R:pps.append(p)
        for D,points in groups.items():
            if len(points)<2:continue
            count+=1; values=defaultdict(list)
            for x,a in points:
                for t in range(-R,R+1):
                    if t!=0:values[D+2*a*q*t+q*q*t*t].append((x,a,t));labels+=1
            for val,fib in values.items():
                assert len(fib)<=1+R*R//(Q*Q)
                for x,a,t in fib:
                    for p in pps:
                        if t%p:
                            primepowerchecks+=1;assert len(fib)==1
                for (x,a,t),(y,b,u) in itertools.combinations(fib,2):
                    delta=t*t-u*u; collisions+=1
                    assert delta%(Q*Q)==0 and delta!=0
                    nontrivial+=1
                    for p in pps:
                        assert t%p==0 and u%p==0
                    if Q>1 and delta%(Q**3)!=0 and sharp is None:
                        sharp=[q,D,x,a,t,y,b,u,delta,val]
        if sharp:witnesses.append(sharp)
        results.append(dict(q=q,Q=Q,multicolumnCircles=count,nonzeroLabels=labels,actualCollisionPairs=collisions,primePowerExclusionChecks=primepowerchecks))
    # Explicit q=3 example from the proof, counted independently.
    q=3; D=4*4*q*q+1; assert D==3*3*q*q+8*8
    assert D+2*q*1*10+q*q*10*10==D+2*q*8*8+q*q*8*8
    assert (100-64)%9==0 and (100-64)%27!=0
    return dict(scopes=results,cubeCounterexamples=witnesses)

if __name__=='__main__':
    print(json.dumps(dict(reconstruction=reconstruction(),shellAudit=shell_audit()),indent=2))
