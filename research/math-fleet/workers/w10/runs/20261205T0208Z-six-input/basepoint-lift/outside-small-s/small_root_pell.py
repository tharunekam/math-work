"""Bounded complete points of prescribed denominator p² on a split cubic's outer component."""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from hashlib import sha256
from itertools import combinations
from math import gcd,isqrt,lcm,prod
from pathlib import Path
import json,sys
from sympy import factorint,divisors,sqrt_mod
from outside import blocks,make,fiber,root

@lru_cache(maxsize=None)
def sfdiv(n):
    x=[1]
    for t in factorint(n):x += [t*j for j in x]
    return set(x)

@lru_cache(maxsize=16384)
def localclasses(m):
    return tuple({d*j*j%m for j in range(m)} for d in range(m))

def allowed(d,rr,p):
    for m in [16,9,5,7,11,13,17,19]:
        residues=localclasses(m)
        if not any(all((4*v-p*p*r)%m in residues[dd%m] for dd,r in zip(d,rr)) for v in range(m)):return False
    return True

def pairs(rr,p):
    sup=[sfdiv(abs(prod(r-s for s in rr if s!=r))) for r in rr]
    cand=[]
    for i,j in combinations(range(3),2):
        h=3-i-j;ds=[]
        for a in sup[i]:
            for b in sup[j]:
                c=a*b//gcd(a,b)**2
                if c not in sup[h]:continue
                assert a*b*c==isqrt(a*b*c)**2
                if allowed([a,b,c],[rr[i],rr[j],rr[h]],p):ds.append((a,b,c))
        cand.append(((len(ds),rr[j]-rr[i]),i,j,h,ds))
    _,i,j,h,ds=min(cand)
    return i,j,h,ds

def norm(D,N,limit,p,st):
    """U²−D V²=N, U,V>0, U≤limit, p∤U. General N>0."""
    if limit*limit<=N:return
    h=isqrt(D)
    if h*h==D:
        for l0 in divisors(N):
            l=int(l0);r=N//l
            if r>l and (r+l)%2==0 and (r-l)%(2*h)==0:
                u=(l+r)//2
                if u<=limit and u%p:yield u,(r-l)//(2*h)
        return
    vm=isqrt((limit*limit-N)//D)
    gs=[1]
    for a,e in factorint(N).items():
        if a!=p:gs=[z*a**k for z in gs for k in range(1+e//2)]
    for g in gs:
        M=N//(g*g);qm=vm//g
        if not qm:continue
        for z0 in ([0] if M==1 else sqrt_mod(D,M,all_roots=True)):
            z=int(z0);assert (z*z-D)%M==0
            P,Q0=-z,M;pm1,pm2,qm1,qm2=1,0,0,1;st['surdStreams']+=1
            while True:
                a=(P+h+(Q0<0))//Q0;pn=a*pm1+pm2;qn=a*qm1+qm2
                if qn>qm:break
                u=M*pn+z*qn
                if u>0 and g*u<=limit and u%p and u*u-D*qn*qn==M:yield g*u,g*qn
                P=a*Q0-P;assert (D-P*P)%Q0==0;Q0=(D-P*P)//Q0
                pm2,pm1,qm2,qm1=pm1,pn,qm1,qn

def points(roots,p,B):
    rr=[int(4*r) for r in roots];assert all(4*r==a for r,a in zip(roots,rr))
    i,j,h,ds=pairs(rr,p);out=set();st=Counter(classes=len(ds))
    for d,e,f in ds:
        D=d*e;N=d*p*p*(rr[j]-rr[i]);bound=isqrt(d*(4*p*p*B-p*p*rr[i]))
        for u,v in norm(D,N,bound,p,st):
            st['normSolutions']+=1
            w,bad=divmod(u,d)
            if bad:continue
            M,bad=divmod(d*w*w+p*p*rr[i],4)
            if bad or M%p==0 or M<=p*p*roots[-1] or M>p*p*B:continue
            y2,bad=divmod(4*M-p*p*rr[h],f)
            if bad or isqrt(y2)**2!=y2:continue
            X=Q(M,p*p);assert X.denominator==p*p and root(prod(X-r for r in roots)) is not None
            out.add(X)
    return out,st

def direct(roots,p,B):
    return {Q(m,p*p) for m in range(max(0,(p*p*roots[-1]).numerator//(p*p*roots[-1]).denominator+1),B*p*p+1) if m%p and root(prod(Q(m,p*p)-r for r in roots)) is not None}

def tests():
    for rs in [[Q(-3),Q(0),Q(2)],[Q(-9,4),Q(-2),Q(2)]]:
        for p in [3,5,11]:
            got,_=points(rs,p,30);assert got==direct(rs,p,30),(rs,p,got^direct(rs,p,30))
    for D in [1,2,3,4,5,6,7,10,11,12,13,17]:
        for n in range(1,45):
            for p in [3,5]:
                want={(u,v) for u in range(1,200) if u%p and u*u>n and (u*u-n)%D==0 and (v:=isqrt((u*u-n)//D))**2==(u*u-n)//D}
                got=set(norm(D,n,199,p,Counter()));assert got==want,(D,n,p,want^got)
    return {'generalNormCases':1056,'prescribedDenominatorCubicCases':6}

def run():
    C=tests();src=Path(__file__).resolve().parents[1]/'bounded-input.tmp'
    B=10**125;out=[];tot=Counter();hist=Counter()
    _,seed=make(src);raw={k:(a,ds) for k,a,ds,_ in blocks(src)};seen={};checks=0
    for row in seed:seen.setdefault((row['label'],row['p']),[]).append(row)
    for (label,p),rows in sorted(seen.items()):
        a,pts=raw[label];roots=sorted(z for z,y in pts.items() if not y);xs,st=points(roots,p,B);tot.update(st)
        ctrl={Q(v['O']) for v in rows};assert ctrl<=xs
        ints={v for v in pts if v.denominator==1}
        h=[];limits=[]
        for o in sorted(xs):
            ds=[o-r for r in roots]
            L=Q(lcm(*(w.numerator for w in ds)),gcd(*(w.denominator for w in ds)))
            assert L.denominator==p*p
            abc,X=fiber(roots,o,xs|ints);lim=(B-o)//L;limits.append(lim);hist[len(X)]+=1
            if X:h.append({'O':str(o),'abc':abc,'marks':X})
        out.append(dict(label=label,p=p,roots=list(map(str,roots)),coordinateNumerators=[int(z*p*p) for z in sorted(xs)],seedOrigins=len(ctrl),statistics=st,minProvedXLimit=min(limits),hits=h))
    print(json.dumps(dict(inputSha256=sha256(src.read_bytes()).hexdigest(),coordinateUpperBound=str(B),controls=C,basepointSeeds=len(seed),curvePrimePairs=len(out),totalOutsideOrigins=sum(len(r['coordinateNumerators']) for r in out),minIntegerInputCovered=min(v['minProvedXLimit'] for v in out),totals=tot,marksPerOutsideOrigin=hist,systems=out),separators=(',',':')))
if __name__=='__main__':
    if len(sys.argv)>1:print(tests())
    else:run()
