"""Verify signed three-generator boxes for four fixed positive legs with modular filtering and exact reconstruction."""
import argparse
from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
from hashlib import sha256
from itertools import combinations
import json,math,subprocess,time
from pathlib import Path
from asymmetric_report import certificate
from exotic_d1 import root
from exotic_elliptic import plus
from transpose_search import rational_square

def gcdv(z):return math.gcd(*(abs(x) for x in z))

def rational_multiple(P,n,A,B):
    T=None
    if n<0:P=(P[0],-P[1]);n=-n
    while n:
        if n%2:T=plus(T,P,A,B)
        if n>1:P=plus(P,P,A,B)
        n//=2
    return T

def half_marked(P,A,B):
    X,Y=P
    r,s,t=root(X),root(X+1),root(X+B)
    assert r*s*t==Y
    halves=[]
    for signs in [(-1,-1,-1),(-1,1,1),(1,-1,1),(1,1,-1)]:
        a,b,c=(s*v for s,v in zip(signs,(r,s,t)))
        v=a*b+b*c+c*a
        H=(X+v,-Y-(a+b+c)*v)
        assert H[1]*H[1]==H[0]*(H[0]+1)*(H[0]+B) and plus(H,H,A,B)==P
        if H[0]>0:halves.append(H)
    return min(halves,key=lambda T:max(T[0].numerator.bit_length(),T[0].denominator.bit_length()))

def relations(base,A,B,H):
    ms=[[rational_multiple(P,j,A,B) for j in range(-H,H+1)] for P in base]
    reverse=defaultdict(list)
    for j,T in enumerate(ms[2]):reverse[T].append(H-j)
    out=[]
    for ai,u in enumerate(ms[0]):
        for bi,v in enumerate(ms[1]):
            for c in reverse.get(plus(u,v,A,B),[]):
                vec=(ai-H,bi-H,c)
                if vec>(0,0,0):out.append(vec)
    return sorted(out,key=lambda z:sum(t*t for t in z))

def reduce(vec,rels,fold_sign=True):
    while True:
        best=vec;bestn=sum(x*x for x in vec)
        for r in rels:
            den=sum(x*x for x in r);at=sum(x*y for x,y in zip(vec,r))//den
            for j in (at,at+1):
                new=tuple(x-j*y for x,y in zip(vec,r));n=sum(i*i for i in new)
                if n<bestn:bestn=n;best=new
        if best==vec:return max(vec,tuple(-v for v in vec)) if fold_sign else vec
        vec=best

def modrat(t,p):return t.numerator*pow(t.denominator,-1,p)%p

def modpoint(T,p):
    if T is None or T[0].denominator%p==0:return None
    return tuple(modrat(v,p) for v in T)

def prime_data(j,primes,count):
    m,_,other,base,_,_=j;result=[]
    for p in primes:
        if any(v.denominator%p==0 for v in [m,*other]):continue
        m2=modrat(m,p)**2%p
        if m2 in (0,1):continue
        aa,bb=[modrat(z,p)**2%p for z in other]
        result.append((p,m2,aa,bb,[modpoint(P,p) for P in base]))
        if len(result)==count:break
    assert len(result)==count
    return result

def addmod(P,Q,p,m2):
    if P is None:return Q
    if Q is None:return P
    x,y=P;u,v=Q
    if x==u and (y+v)%p==0:return None
    if x==u:t=((3*x*x+2*(1+m2)*x+m2)*pow(2*y,-1,p))%p
    else:t=((v-y)*pow(u-x,-1,p))%p
    xx=(t*t-1-m2-x-u)%p
    return xx,(t*(x-xx)-y)%p

def testmod(vec,branch,data,shift=None):
    for p,m2,a,b,base in data:
        X=modpoint(shift,p)
        for n,T in zip(vec,base):
            if T is None:continue
            if n<0:T=(T[0],-T[1]%p);n=-n
            while n:
                if n%2:X=addmod(X,T,p,m2)
                if n>1:T=addmod(T,T,p,m2)
                n//=2
        if X is None:continue
        x=X[0]
        if branch:
            if x==0:continue
            x=m2*pow(x,-1,p)%p
        if any(pow((x+t)%p,(p-1)//2,p)==p-1 for t in (0,1,m2,a,b)):return False
    return True

def build_curves(sources,half=False):
    curves=[];charts={};representatives=set();used=[]
    for f in sources:
        for z in json.loads(f.read_bytes())['charts']:
            idx=z['id'];L=list(map(F,z['five_legs'][1:]));R=list(map(F,z['four_legs'][1:]))
            forward=lambda xs:tuple(t/min(xs) for t in sorted(xs))
            shape=min(forward(L),forward([1/t for t in L]))
            if shape in representatives:continue
            representatives.add(shape);charts[idx]=(L,R);used.append(idx)
            for x,y in combinations(L,2):
                m=y/x;A=1+m*m;B=m*m;others=[z/x for z in L if z not in (x,y)];base=[]
                for r in R:
                    X=(r/x)**2
                    Y=root(X)*root(X+1)*root(X+B);assert Y*Y==X*(X+1)*(X+B)
                    base.append(half_marked((X,Y),A,B) if half else (X,Y))
                curves.append((m,x,others,base,idx,(x,y)))
    return curves,charts,used

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--sources',type=Path,nargs='+',required=True);p.add_argument('--binary',type=Path,required=True);p.add_argument('--bound',type=int,required=True)
    p.add_argument('--primes',type=int,default=32);p.add_argument('--extra-primes',type=int,default=40);p.add_argument('--relation-radius',type=int,default=5)
    p.add_argument('--half-generators',action='store_true');p.add_argument('--groups',type=int,nargs='*');p.add_argument('--out',type=Path,required=True);o=p.parse_args()
    curves,charts,used=build_curves(o.sources,o.half_generators)
    ps=[p for p in range(11,2000) if all(p%d for d in range(2,math.isqrt(p)+1))]
    payload=[];ids=o.groups if o.groups is not None else list(range(len(curves)));fibres={}
    for i in ids:
        arr=prime_data(curves[i],ps,o.primes+o.extra_primes);fibres[i]=arr
        payload.append(f'{i} {o.primes}')
        for p,m2,a,b,base in arr[:o.primes]:
            nums=[p,m2,a,b,*[u for T in base for u in ((-1,0) if T is None else T)]]
            payload.append(' '.join(map(str,nums)))
    txt='\n'.join(payload)+'\n';start=time.monotonic()
    raw=Path(str(o.out)+'.raw')
    with raw.open('wb') as f:subprocess.run([o.binary.resolve(),str(o.bound)],input=txt.encode(),stdout=f,check=True)
    native=time.monotonic()-start
    groups=defaultdict(list);summaries={}
    for line in raw.read_text().splitlines():
        kind,*v=line.split();v=list(map(int,v))
        if kind=='pass':groups[v[0]].append((tuple(v[1:4]),v[4]));continue
        i,k,B,n=v;assert k==o.primes and B==o.bound and n==len(groups[i]);summaries[i]=n
    assert sorted(summaries)==sorted(ids)
    reports=[];witnesses=[]
    for i in ids:
        m,x,other,base,source,pair=curves[i];L,R=charts[source];B=m*m;A=1+B
        rel=relations(base,A,B,o.relation_radius);seen=set();initial=set(groups[i])
        assert all((tuple((2 if o.half_generators else 1)*int(k==j) for k in range(3)),0) in initial for j in range(3))
        @lru_cache(maxsize=None)
        def coord(vec):
            T=None
            for u,n in zip(base,vec):T=plus(T,rational_multiple(u,n,A,B),A,B)
            if T:assert T[1]*T[1]==T[0]*(T[0]+1)*(T[0]+B)
            return T
        exact=0;got=set();pairhits=0
        for vec,branch in groups[i]:
            v=reduce(vec,rel);k=v,branch
            if k in seen:continue
            seen.add(k)
            if not testmod(v,branch,fibres[i][o.primes:]):continue
            exact+=1;T=coord(v)
            if T is None or T[0]<=0:continue
            X=B/T[0] if branch else T[0]
            if not all(rational_square(Z) for Z in [X+1,X+B,*[X+z*z for z in other]]):continue
            if not rational_square(X):continue
            r=x*root(X);assert all(rational_square(r*r+z*z) for z in L)
            pairhits+=1;got.add(r)
            if r not in R:
                w=certificate([F(0),*[q*q for q in R],r*r],[F(0),*[q*q for q in L]])
                print('FIVE',source,i,vec,branch,json.dumps(w),flush=True);witnesses.append(w)
        assert set(R)<=got
        reports.append(dict(group=i,source=source,pair=list(map(str,pair)),native_survivors=summaries[i],small_exact_relations=rel,
            reduced_candidates=len(seen),rational_evaluations=exact,matching_subgroup_points=pairhits,variable_legs=list(map(str,sorted(got)))))
    st=dict(charts=used,halved_marked_generators=o.half_generators,scanned_groups=ids,bound=o.bound,native_primes=o.primes,additional_primes=o.extra_primes,relation_search_radius=o.relation_radius,
            signed_nonzero_vectors_per_curve=((2*o.bound+1)**3-1)//2,total_vectors=len(ids)*((2*o.bound+1)**3-1)//2,
            native_seconds=native,total_seconds=time.monotonic()-start,raw_sha256=sha256(raw.read_bytes()).hexdigest(),input_sha256=sha256(txt.encode()).hexdigest(),
            exact_summaries=reports,witnesses=witnesses)
    Path(str(o.out)+'.json').write_text(json.dumps(st,separators=(',',':'))+'\n');print(len(ids),'groups',st['total_vectors'],'vectors',sum(summaries.values()),'native survivors',sum(r['rational_evaluations'] for r in reports),'exact evaluations',len(witnesses),'full',flush=True)
if __name__=='__main__':main()
