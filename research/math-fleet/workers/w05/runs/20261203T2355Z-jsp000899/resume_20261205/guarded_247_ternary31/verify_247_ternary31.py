"""Exact replay of two 2+4+7 ternary forest blocks, not a full geometry proof."""
import hashlib,sys
from pathlib import Path
from collections import Counter,defaultdict
from itertools import combinations,product
from functools import lru_cache
from math import comb,prod
import sympy as s
V=x,y,z=s.symbols('x y z'); Q=s.QQ
P=lambda e:s.Poly(e,*V,domain=Q)
H={x:s.Rational(1,4),y:s.Rational(3,5),z:s.Rational(3,5)}
def chord(i,j):return (i,j-i) if j-i<=6 else (j,13+i-j)
def lengths(J,mask,w):
    J=set(J); K={i for i in range(13) if mask>>i&1}
    E={tuple(sorted((i,(i+6)%13))) for i in range(13) if (i-6)%13 not in J}|{tuple(sorted((i,(i+5)%13))) for i in J-K}
    ns=[sorted([b if a==i else a for a,b in E if i in (a,b)],key=lambda j:(j-i)%13) for i in range(13)]
    adj=defaultdict(list); ori=lambda a,b:1 if a<b else -1
    for c,n in enumerate(ns):
        for a,b in zip(n,n[1:]):
            assert (b-a)%13==1
            u,v=tuple(sorted((c,a))),tuple(sorted((c,b))); k=int(w[a])-1; assert 0<=k<3
            sign=ori(c,a)*ori(c,b);adj[u].append((v,sign,k,1));adj[v].append((u,sign,k,-1))
    dirs={}
    for root in sorted(E):
        if root in dirs:continue
        dirs[root]=(1,(0,0,0)); q=[root]
        for a in q:
            sign,e=dirs[a]
            for b,f,k,d in adj[a]:
                h=list(e);h[k]+=d;val=(sign*f,tuple(h))
                if b in dirs:assert dirs[b]==val
                else:dirs[b]=val;q.append(b)
    assert len(dirs)==10
    # Unique tree paths, not a vertex-coordinate reconstruction.
    out={}
    for a,b in combinations(range(13),2):
        q=[(a,-1,[])];found=None
        for i,parent,path in q:
            if i==b:found=path;break
            for j in ns[i]:
                if j==parent:continue
                sign,e=dirs[tuple(sorted((i,j)))];q.append((j,i,path+[(ori(i,j)*sign,e)]))
        if found is None:continue
        f=Counter()
        for sign,k in found:
            for t,l in found:
                h=tuple(i-j for i,j in zip(k,l));f[min(h,tuple(-v for v in h))]+=sign*t
        out[chord(a,b)]=tuple(sorted((h,c) for h,c in f.items() if c))
    assert len(out)==28
    return out
@lru_cache(None)
def numerator(f,A):
    ans=P(0)
    for k,c in f:
        # Re prod (1+i*t)^(2|k|), taking conjugates for negative k.
        re,im=P(1),P(0)
        for t,h,m in zip(V,k,A):
            u=P(1-t*t);v=P((2 if h>=0 else -2)*t)
            for _ in range(abs(h)):re,im=re*u-im*v,re*v+im*u
            d=P(1+t*t)**(m-abs(h));re*=d;im*=d
        ans+=c*re
    return ans
@lru_cache(None)
def nonzero(p):
    """All Bernstein coefficients same weak sign, one strict, in an open box."""
    def test(d,bounds):
        M=[max(k[i] for k in d) for i in range(3)]; signs=set()
        for j in product(*(range(m+1) for m in M)):
            a=sum(c*prod(h**k0*s.Rational(comb(j0,k0),comb(m,k0)) for h,k0,j0,m in zip(bounds,k,j,M)) for k,c in d.items() if all(i<=v for i,v in zip(k,j)))
            if a:signs.add(a>0)
            if len(signs)>1:return False
        return bool(signs)
    if p.is_zero:return False
    d=p.as_dict()
    return test(d,[H[t] for t in V]) or test({(i,i+j,i+j+k):c for (i,j,k),c in d.items()},[1,1,H[z]])
@lru_cache(None)
def strip(p):
    if p.is_zero:return p
    r=P(1)
    for f,_ in p.factor_list()[1]:
        if not nonzero(f):r*=f
    return r.monic()
def subst(L,t,N,D,G):
    # Shared denominator clearing preserves equalities and homogeneous Gram minors.
    m=max(p.degree(t) for p in L);i=V.index(t) if L[0].gens==V else L[0].gens.index(t)
    return [s.Poly(sum(c*N**k[i]*D**(m-k[i])*prod(v**a for j,(v,a) in enumerate(zip(p.gens,k)) if j!=i) for k,c in p.terms()),*G,domain=Q) for p in L]
def equations(L,r):return [a-b for i,a in enumerate(L) for j,b in enumerate(L[:i]) if r[i]==r[j] and a!=b]
def roots(p,t):
    if p.is_zero:return True
    p=p.sqf_part();p=p.exquo(p.gcd(s.Poly(t*(t-H[t]),t,domain=Q)))
    return p.degree()>0 and p.count_roots(0,H[t])>0
def gcd_all(E,t):
    g=s.Poly(0,t,domain=Q)
    for p in E:g=g.gcd(p)
    return g
def gram(L):
    a,b,c,d,e,f=L; u=a+b-d;v=a+c-e;w=b+c-f
    return 8*a*b*c+2*u*v*w-2*a*w*w-2*b*v*v-2*c*u*u
def ideal(eqs):
    if any(e.total_degree()==0 and not e.is_zero for e in eqs):return True
    if not eqs:return False
    for g in s.groebner([e.as_expr() for e in eqs],*V,order='grevlex').polys:
        p=P(g.as_expr())
        if nonzero(p):return True
        vs=[t for t in V if p.degree(t)>0]
        if len(vs)==1 and not roots(s.Poly(p.as_expr(),vs[0],domain=Q),vs[0]):return True
    return False

def fiber(L,rs,eqs,groups,ints,ls):
    for e in sorted(eqs,key=lambda e:(e.total_degree(),str(e.as_expr()))):
        if e.degree(z)!=1:continue
        D=e.as_expr().coeff(z);N=-e.as_expr().subs(z,0)
        if not nonzero(P(D)):continue
        B=subst(L,z,N,D,(x,y));es={s.Poly(strip(P(a.as_expr())).as_expr(),x,y,domain=Q) for a in equations(B,rs)}
        if any(a.total_degree()==0 for a in es):return 'constant_after_fiber'
        for elim,t in ((y,x),(x,y)):
            seeds=sorted([a for a in es if a.degree(elim)>0],key=lambda p:(p.degree(elim),p.total_degree(),str(p.as_expr())))
            if not seeds:continue
            seed=seeds[0]
            def res(a):return s.Poly(s.resultant(seed.as_expr(),a.as_expr(),elim),t,domain=Q)
            g=gcd_all((res(a) for a in es if a!=seed),t)
            if not roots(g,t):return 'resultant_equalities'
            if g.is_zero:continue
            fixed=ints.copy();rep={}
            for (_,ks),rank,p in zip(groups,rs,B):
                rep.setdefault(rank,p)
                for k in ks:fixed[k]=(rank,rank)
            for quad in combinations(range(13),4):
                cs=[chord(i,j) for i,j in combinations(quad,2)]; rr=[fixed[k] for k in cs]
                if all(k in ls for k in cs) or any(a!=b or a not in rep for a,b in rr):continue
                gm=s.Poly(g.as_expr(),x,y,domain=Q);h=gram([rep[a].rem(gm) for a,b in rr]).rem(gm)
                if h.is_zero:continue
                g=g.gcd(res(h))
                if not roots(g,t):return 'resultant_gram'
    return None

def verify(J,mask,w,r):
    ls=lengths(J,mask,w);groups=defaultdict(list)
    for k,f in ls.items():groups[f].append(k)
    groups=list(groups.items()); A=tuple(max(abs(k[i]) for f,_ in groups for k,c in f) for i in range(3)); L=[numerator(f,A) for f,_ in groups]
    ints={(i,t):(int(r[2*(6*i+t-1)]),int(r[2*(6*i+t-1)+1])) for i in range(13) for t in range(1,7)}
    R=[range(max(ints[k][0] for k in ks),min(ints[k][1] for k in ks)+1) for f,ks in groups];C=Counter()
    for ranks in product(*R):
        eqs={strip(e) for e in equations(L,ranks)}
        reason=fiber(L,ranks,eqs,groups,ints,ls)
        if reason is None and ideal(eqs):reason='ideal'
        assert reason is not None,(J,mask,w,ranks)
        C[reason]+=1
    assert sum(C.values())==prod(map(len,R));return C

if __name__=='__main__':
    raw=Path(sys.argv[1]).read_bytes();assert hashlib.sha256(raw).hexdigest()=='ebbcaf919f1842e07112f41a03c66d88735c32357160f46478440e2f8d566d54'
    selected=[];active=False
    for l in raw.decode().splitlines():
        if l.startswith('shape '):
            _,sh,_,m=l.split();J=tuple(map(int,sh.rstrip(',').split(',')));mask=int(m);active=J in ((0,1,2,3),(0,1,3)) and mask==11
        elif active:
            _,w,_,r=l.split()
            if len(set(w)-{'0'})==3:selected.append((J,mask,w,r))
    assert Counter(J for J,_,_,_ in selected)=={(0,1,2,3):10,(0,1,3):10}
    indices=range(20) if len(sys.argv)==2 else [int(sys.argv[2])];total=Counter()
    for i in indices:
        c=verify(*selected[i]);total.update(c);print(i,selected[i][:3],dict(c),flush=True)
    print('TOTAL',dict(total),flush=True)
    if len(sys.argv)==2:assert sum(total.values())==54
