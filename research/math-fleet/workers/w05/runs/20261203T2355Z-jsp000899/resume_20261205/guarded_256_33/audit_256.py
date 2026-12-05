"""Alternate full exact replay of the four selected (2,5,6) graph blocks.
No imports from the first solver. Component coordinates, binomial numerator,
positive-orthant coefficient test, determinant expansion and projection.
"""
import sys,json,hashlib
from pathlib import Path
from collections import Counter,defaultdict
from itertools import combinations,product,permutations
from math import comb,prod
from functools import lru_cache
import sympy as S
x,y=S.symbols('x y');V=(x,y);P=lambda e:S.Poly(e,*V,domain=S.QQ);Z=P(0);O=P(1)
H={x:S.Rational(1,4),y:S.Rational(3,5)}
N=13

def ck(a,b):return (a,b-a) if b-a<=6 else (b,13+a-b)

def coordinate_lengths(J,K,w):
    e=[]
    for a in range(N):
        if (a-6)%N not in J:e.append((a,(a+6)%N))
        if a in J and not K>>a&1:e.append((a,(a+5)%N))
    ns=[sorted([b if a==i else a for a,b in e if i in (a,b)],key=lambda j:(j-i)%N) for i in range(N)]
    labels=sorted(set(w)-{'0'});assert 1<=len(labels)<=2
    def inc(i,a,b):
        h=[0,0];p,q=ns[i].index(a),ns[i].index(b)
        for z in range(min(p,q),max(p,q)):
            k=labels.index(w[ns[i][z]]);h[k]+=1 if q>p else -1
        return tuple(h)
    co={};comp={};sizes=[]
    for root in range(N):
        if root in co:continue
        co[root]=Counter();comp[root]=root;q=[(root,None,(0,0),1)];sizes.append(0)
        for i,pa,e,sign in q:
            sizes[-1]+=1
            for j in ns[i]:
                if j==pa:continue
                assert j not in co
                z=inc(i,ns[i][0] if pa is None else pa,j);h=tuple(a+b for a,b in zip(e,z))
                a=co[i].copy();a[h]+=sign;co[j]=a;comp[j]=root;q.append((j,i,h,-sign))
    assert sorted(sizes)==[2,5,6]
    out={}
    for a,b in combinations(range(N),2):
        if comp[a]!=comp[b]:continue
        d=co[b].copy();d.subtract(co[a]);v=Counter()
        for e,i in d.items():
            for f,j in d.items():
                h=tuple(a-b for a,b in zip(e,f));v[min(h,tuple(-a for a in h))]+=i*j
        out[ck(a,b)]=tuple(sorted((h,c) for h,c in v.items() if c))
    assert len(out)==26
    return out

@lru_cache(None)
def num(h,A):
    e=Z
    for i,j in product(range(2*abs(h[0])+1),range(2*abs(h[1])+1)):
        if (i+j)%2:continue
        c=comb(2*abs(h[0]),i)*comb(2*abs(h[1]),j)*(-1)**((i+j)//2+(i if h[0]<0 else 0)+(j if h[1]<0 else 0))
        e+=P(c*x**i*y**j)
    return e*P(1+x*x)**(A[0]-abs(h[0]))*P(1+y*y)**(A[1]-abs(h[1]))

@lru_cache(None)
def orthant(p,a,b):
    if p.is_zero:return 0
    m,n=int(p.degree(x)),int(p.degree(y));d=Counter()
    for (i,j),c in p.terms():
        for k,l in product(range(m-i+1),range(n-j+1)):
            d[i+k,j+l]+=c*a**i*b**j*comb(m-i,k)*comb(n-j,l)
    signs={1 if v>0 else -1 for v in d.values() if v}
    return next(iter(signs)) if len(signs)==1 else None

@lru_cache(None)
def sgn(p):
    for q,a,b in ((p,H[x],H[y]),(P(p.as_expr().subs(x,x*y)),S.Integer(1),H[y]),(P(p.as_expr().subs(y,x+(H[y]-x)*y)),H[x],S.Integer(1))):
        z=orthant(q,a,b)
        if z is not None:return z
    return None

@lru_cache(None)
def stripped(p):
    if p.is_zero:return 0,O
    c,fs=p.factor_list();a=1 if c>0 else -1;r=O
    for f,k in fs:
        z=sgn(f)
        if z is None:r*=f
        else:a*=z**k
    return (a if r.total_degree()==0 else None),r.monic()

@lru_cache(None)
def has_root(p,u):
    p=S.Poly(p,u,domain=S.QQ)
    if p.is_zero:return True
    p=p.sqf_part();p=p.exquo(p.gcd(S.Poly(u*(u-H[u]),u,domain=S.QQ)))
    return p.degree()>0 and p.count_roots(0,H[u])>0

@lru_cache(None)
def impossible(eqs):
    es=[p for p in eqs if not p.is_zero]
    for p in es:
        vs=[t for t in V if p.degree(t)>0]
        if not vs or len(vs)==1 and not has_root(p.as_expr(),vs[0]):return True
    if len(es)<2:return False
    for a,b in combinations(es,2):
        if a.gcd(b).total_degree():continue
        for t,u in ((y,x),(x,y)):
            if not has_root(S.resultant(a.as_expr(),b.as_expr(),t),u):return True
    for vv in (V,V[::-1]):
        gb=S.groebner([p.as_expr() for p in es],*vv,order='lex')
        for h in gb.polys:
            p=P(h.as_expr());vs=[t for t in V if p.degree(t)>0]
            if not vs or len(vs)==1 and not has_root(p.as_expr(),vs[0]):return True
    return False

@lru_cache(None)
def determinant(L):
    a,b,c,d,e,f=L;M=((2*a,a+b-d,a+c-e),(a+b-d,2*b,b+c-f),(a+c-e,b+c-f,2*c));z=Z
    for q in permutations(range(3)):
        sign=(-1)**sum(q[i]>q[j] for i,j in combinations(range(3),2));z+=sign*M[0][q[0]]*M[1][q[1]]*M[2][q[2]]
    return z

@lru_cache(None)
def fiber_num(p,t,u,R):return S.Poly(S.cancel(p.as_expr().subs(t,R)).as_numer_denom()[0],u,domain=S.QQ)

def fiber(eqs):
    for p in sorted(eqs,key=lambda p:(p.total_degree(),str(p))):
        for t,u in ((y,x),(x,y)):
            if p.degree(t)==1:
                D=P(p.as_expr().coeff(t));a=sgn(D)
                if a in (-1,1):return t,u,S.cancel(-p.as_expr().subs(t,0)/D.as_expr())
    return None

def canonical(eqs):return tuple(sorted(set(eqs),key=str))

def verify(J,K,w,r):
    d=coordinate_lengths(J,K,w);gs=defaultdict(list)
    for k,f in d.items():gs[f].append(k)
    groups=list(gs.items());A=tuple(max(abs(h[i]) for f,_ in groups for h,c in f) for i in range(2));L=[sum((c*num(h,A) for h,c in f),Z) for f,_ in groups]
    ints={(i,t):(int(r[2*(6*i+t-1)]),int(r[2*(6*i+t-1)+1])) for i in range(N) for t in range(1,7)}
    R=[range(max(ints[k][0] for k in ks),min(ints[k][1] for k in ks)+1) for f,ks in groups]
    fs={(i,j):stripped(a-b) for i,a in enumerate(L) for j,b in enumerate(L[:i])}
    C=Counter();surv=[]
    for ranks in product(*R):
        if any(z is not None and z!=((ranks[i]>ranks[j])-(ranks[i]<ranks[j])) for (i,j),(z,p) in fs.items()):C['sign']+=1;continue
        es=canonical(p for (i,j),(z,p) in fs.items() if ranks[i]==ranks[j] and L[i]!=L[j]);
        if impossible(es):C['equality']+=1;continue
        rep={};fix=ints.copy()
        for (_,ks),p,rank in zip(groups,L,ranks):
            rep.setdefault(rank,p)
            for k in ks:fix[k]=(rank,rank)
        quart=[]
        for q in combinations(range(N),4):
            ks=[ck(a,b) for a,b in combinations(q,2)];rr=[range(fix[k][0],fix[k][1]+1) for k in ks]
            if all(k in d for k in ks) or any(any(a not in rep for a in ra) for ra in rr):continue
            if prod(map(len,rr))<=32:quart.append((prod(map(len,rr)),q,rr))
        quart.sort();done=False
        f=fiber(es)
        if f:
            t,u,R0=f;g=S.Poly(0,u,domain=S.QQ)
            for p in es:g=g.gcd(fiber_num(p,*f))
            for _,q,rr in quart:
                U=S.Poly(1,u,domain=S.QQ)
                for rr0 in product(*rr):
                    h=fiber_num(determinant(tuple(rep[a] for a in rr0)),*f)
                    if not g.is_zero:h=g.gcd(h)
                    if h.is_zero:U=h;break
                    if has_root(h.as_expr(),u):U=U.lcm(h.sqf_part())
                g=g.gcd(U)
                if not has_root(g.as_expr(),u):C['fiber_gram']+=1;done=True;break
        if done:continue
        for _,q,rr in quart:
            ok=False
            for rr0 in product(*rr):
                h=determinant(tuple(rep[a] for a in rr0));sg,p=stripped(h)
                if sg not in (-1,1) and (h.is_zero or not impossible(canonical(es+(p,)))):ok=True;break
            if not ok:C['gram']+=1;done=True;break
        if not done:surv.append(ranks);C['unresolved']+=1
    assert sum(C.values())==prod(map(len,R));return C,surv

if __name__=='__main__':
    raw=Path(sys.argv[1]).read_bytes();assert hashlib.sha256(raw).hexdigest()=='c33ff14990d041d973ae27f76389901d0cbf69fb6a960076744fc0ededc7e81e'
    wanted={((0,1,2,4,5),19),((0,1,2,4,5),38),((0,1,2,3,5),38),((0,1,2,4,5),50)};out=[];C=Counter(); idx=int(sys.argv[3]) if len(sys.argv)>3 else None
    if idx is not None:wanted={sorted(wanted)[idx]}
    for l in raw.decode().splitlines():
        if l.startswith('shape '):_,j,_,k=l.split();J=tuple(map(int,j.rstrip(',').split(',')));K=int(k)
        elif (J,K) in wanted:
            _,w,_,r=l.split();c,s=verify(J,K,w,r);C.update(c);a={'J':J,'mask':K,'word':w,'counts':dict(c),'unresolved':s};out.append(a);print(json.dumps(a),flush=True)
            Path(sys.argv[2]).write_text(json.dumps(out,indent=2)+'\n')
    assert len(out)==(26 if idx is None else [7,6,6,7][idx]);assert sum(C.values())==(80 if idx is None else [26,14,14,26][idx])
    print('TOTAL',dict(C),flush=True);assert not C['unresolved']
