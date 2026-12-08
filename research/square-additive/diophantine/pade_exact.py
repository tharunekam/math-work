"""Recover all finite rational missing-column parameters remaining after the local Padé sieve."""
import argparse,itertools,json,math,time
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
from asymmetric_report import certificate
from genus_two_intersections import sqrtq
from transpose_search import rational_square

def trim(a):
    while a and not a[-1]:a.pop()
    return a
def plus(p,q,k=1):return trim([(p[i] if i<len(p) else 0)+k*(q[i] if i<len(q) else 0) for i in range(max(len(p),len(q)))])
def scale(p,a):return trim([x*a for x in p])
def mul(p,q):
    if not p or not q:return []
    r=[0]*(len(p)+len(q)-1)
    for i,a in enumerate(p):
        for j,b in enumerate(q):r[i+j]+=a*b
    return trim(r)
def monic(roots):
    p=[1]
    for r in roots:p=mul(p,[-r,1])
    return p
def divide(p,q):
    assert q[-1]==1;r=p[:];z=[0]*max(0,len(p)-len(q)+1)
    for i in range(len(z)-1,-1,-1):
        a=r[i+len(q)-1];z[i]=a
        for k,b in enumerate(q):r[i+k]-=a*b
    return trim(z),trim(r)
def ev(p,x):
    a=0
    for y in reversed(p):a=a*x+y
    return a
def primitive(p):
    p=trim(list(p))
    if not p:return []
    d=math.gcd(*p)*(1 if p[-1]>0 else -1)
    return [x//d for x in p]
def hermite(t,idx,jets):
    m=len(idx);g=[0]*m;u=[1];dd=[]
    for i,z in enumerate(idx):
        h=[jets[z][0]]
        for k in range(1,i+1):
            prev=idx[i-k];h.append(jets[z][k] if prev==z else F(h[-1]-dd[-1][k-1],t[z]-t[prev]))
        dd.append(h)
        for k,a in enumerate(u):g[k]+=a*h[-1]
        u=mul(u,[-t[z],1])
    return g
def field_clean(D):
    D={k:p for k,p in D.items() if p}
    if not D:return {}
    n=math.gcd(*(v for p in D.values() for v in p))
    return {k:[v//n for v in p] for k,p in D.items()}
def field_mul(A,B,rad):
    out={}
    for i,p in A.items():
        for j,q in B.items():
            k=i^j;v=mul(mul(p,q),rad[i&j]);out[k]=plus(out.get(k,[]),v)
    return out
def field_add(A,B,k):return {i:plus(A.get(i,[]),B.get(i,[]),k) for i in A.keys()|B.keys()}

def model(t,c,m):
    idx=[j for j,n in enumerate(m) for _ in range(n)]
    U=monic([t[j] for j in idx]);L=monic([-t[j] for j,n in enumerate(m) for _ in range(n-1)])
    parts=[[[] for i in range(4)] for k in range(3)]
    for i,a in enumerate(t):
        M=math.prod(math.isqrt(a+v) for v in c)
        if not M:assert m[i]==1;continue
        assert all(math.isqrt(a+v)**2==a+v for v in c)
        s=sum(F(1,a+v) for v in c);s2=sum(F(1,(a+v)**2) for v in c)
        jets=[scale(L,M)]
        if m[i]>=2:
            l1,r=divide(L,[a,1]);assert not r
            jets.append(scale(plus(scale(L,s),l1),F(M,2)))
        if m[i]>=3:
            l2,r=divide(l1,[a,1]);assert not r
            jets.append(scale(plus(plus(scale(L,s*s-2*s2),scale(l1,2*s)),l2,-1),F(M,8)))
        for j,J in enumerate(jets):
            base=[[F(0)]*n for n in m];base[i][j]=1
            V=hermite(t,idx,base)
            for k in range(3):parts[k][i]=plus(parts[k][i],scale(J,V[3+k]))
    den=math.lcm(*(x.denominator if isinstance(x,F) else 1 for row in parts for p in row for x in p))
    vals=[{1<<i:[int(x*den) for x in pol] for i,pol in enumerate(row) if pol} for row in parts]
    rad={mask:monic([-a for i,a in enumerate(t) if mask>>i&1]) for mask in range(16)}
    a,b,d=vals
    D=field_add(field_mul(d,a,rad),field_mul(d,d,rad),-U[4]);D=field_add(D,field_mul(b,d,rad),U[5]);D=field_add(D,field_mul(b,b,rad),-1);D=field_clean(D)
    for i in range(3):
        even={k:v for k,v in D.items() if not k>>i&1};odd={k:v for k,v in D.items() if k>>i&1}
        D=field_clean(field_add(field_mul(even,even,rad),field_mul(odd,odd,rad),-1))
    assert D.keys()<={0}
    return primitive(D.get(0,[])),U,idx

def primes(n):
    for p in range(2,n):
        if all(p%d for d in range(2,math.isqrt(p)+1)):yield p
def modval(P,x,p):
    v=0
    for a in reversed(P):v=(v*x+a)%p
    return v
def rational_reconstruct(x,M,A,B):
    p,q=M,x;s,t=0,1
    while q>A:
        a=p//q;p,q=q,p-a*q;s,t=t,s-a*t
    if not t:return None
    zz=F(q,t)
    return zz if abs(zz.numerator)<=A and zz.denominator<=B and (zz.numerator-zz.denominator*x)%M==0 else None

def rational_roots(P,obvious):
    original=P[:];roots=set();meta={}
    for x in sorted(set(obvious)|{0}):
        if len(P)>1 and ev(P,x)==0:
            roots.add(F(x))
            while len(P)>1 and ev(P,x)==0:P,r=divide(P,[-x,1]);assert not r
    P=primitive(P)
    if len(P)<=1:return roots,dict(mode='known linear factors')
    if len(P)==2:roots.add(F(-P[0],P[1]));return roots,dict(mode='linear residual')
    dP=[i*P[i] for i in range(1,len(P))]
    best=None
    for p in primes(450):
        if not P[-1]%p:continue
        pp=[v%p for v in P];rr=[x for x in range(p) if not modval(pp,x,p)]
        if not rr:return roots,dict(mode='prime',prime=p)
        if all(modval(dP,x,p) for x in rr) and (best is None or len(rr)<len(best[1])):best=(p,rr)
        if best and len(best[1])==1 and p>60:break
    if best is None:
        from sympy import Poly,Symbol,ZZ
        z=Poly.from_list(list(reversed(P)),gens=Symbol('x'),domain=ZZ);v=[int(x) for x in reversed(z.sqf_part().all_coeffs())]
        if len(v)<len(P):
            q,m=rational_roots(v,[]);roots.update(q);return roots,dict(mode='squarefree',sub=m)
        rr=z.ground_roots();roots.update(F(int(x.p),int(x.q)) for x in rr);return roots,dict(mode='exact ground factorization')
    p,res=best;A,B=abs(P[0]),abs(P[-1]);assert A*B
    out=[];maxbits=0
    for x in res:
        M=p
        while M<=2*A*B:
            N=M*M;x=(x-modval(P,x,N)*pow(modval(dP,x,N),-1,N))%N;M=N
        maxbits=M.bit_length();v=rational_reconstruct(x,M,A,B)
        if v is not None and not ev(P,v):roots.add(v);out.append(str(v))
    assert all(not ev(original,x) for x in roots)
    return roots,dict(mode='Hensel',prime=p,roots_mod_p=len(res),modulus_bits=maxbits,new=out)

def verify_candidate(t,c,m,U,idx,C):
    labels=[*c,C];f=monic([-x for x in labels]);Y=[sqrtq(math.prod(x+b for b in labels)) for x in t]
    if any(not y and n>1 for y,n in zip(Y,m)):return []
    jets=[]
    for x,y,n in zip(t,Y,m):
        h=[y]
        for k in range(1,n):
            df=sum(math.comb(j,k)*v*x**(j-k) for j,v in enumerate(f) if j>=k)
            h.append((df-sum(h[j]*h[k-j] for j in range(1,k)))/(2*y))
        jets.append(h)
    nz=[i for i,y in enumerate(Y) if y];hits=[]
    for ss in itertools.product((1,-1),repeat=len(nz)-1):
        signs=dict(zip(nz,(1,*ss)));jj=[[signs.get(i,0)*v for v in h] for i,h in enumerate(jets)];V=hermite(t,idx,jj)
        if not V[5]:continue
        H=[U[5]-V[4]/V[5],F(1)];_,g=divide(mul(H,V),U)
        if len(g)>4 or ev(g,-H[0])==0:continue
        q,rem=divide(plus(mul(f,mul(H,H)),mul(g,g),-1),U)
        assert not rem and len(q)==2 and q[1]==1;w=-q[0];ok=all(rational_square(w+y) for y in labels)
        if C not in c:assert ok
        hits.append([str(w),ok,list(map(str,H)),list(map(str,g))])
    return hits

def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--input',type=Path,required=True);ap.add_argument('--out',type=Path,required=True);ap.add_argument('--limit',type=int);o=ap.parse_args();start=time.monotonic()
    cases=json.loads(o.input.read_bytes())['unresolved'];out=[];ww=[];counts=Counter();indeterminate=[]
    for i,(_,origin,ts,cs,extra) in enumerate(cases[:o.limit]):
        r=list(map(F,ts));c=list(map(F,cs));sc=math.lcm(*(sqrtq(x+y).denominator for x in r for y in c))**2
        t=[int(x*sc) for x in r];b=[int(x*sc) for x in c];assert all(x==v*sc for x,v in zip(t+b,r+c))
        m=[1]*4
        for j in extra:m[j]+=1
        P,U,idx=model(t,b,m)
        if not P:indeterminate.append([origin,extra]);continue
        rr,method=rational_roots(P,[*b,*[-q for q in t]]);counts[method['mode']]+=1
        candidates=[]
        for C in sorted(rr):
            if not all(rational_square(C+x) for x in t):continue
            z=verify_candidate(t,b,m,U,idx,C);candidates.append([str(C),z])
            for sw,ok,H,g in z:
                w=F(sw)
                if C not in b and w not in t and ok:
                    cert=certificate([*t,w],[*b,C]);ww.append(cert);print('FIVE',origin,cert,flush=True)
                    Path(str(o.out)+'.fifth.json').write_text(json.dumps(ww)+'\n')
        out.append([i,sc,len(P)-1,sha256(json.dumps(list(map(str,P)),separators=(',',':')).encode()).hexdigest(),list(map(str,sorted(rr))),method,candidates])
        if (i+1)%25==0:print('exact',i+1,'of',len(cases),'zero polynomial',len(indeterminate),'witnesses',len(ww),flush=True)
    st=dict(source=o.input.name,source_sha256=sha256(o.input.read_bytes()).hexdigest(),checked=len(out),outcomes=counts,identically_zero=indeterminate,records=out,witnesses=ww,seconds=time.monotonic()-start)
    Path(str(o.out)+'.json').write_text(json.dumps(st,separators=(',',':'))+'\n');print(len(out),dict(counts),'zero',len(indeterminate),'full',len(ww),flush=True)
if __name__=='__main__':main()
