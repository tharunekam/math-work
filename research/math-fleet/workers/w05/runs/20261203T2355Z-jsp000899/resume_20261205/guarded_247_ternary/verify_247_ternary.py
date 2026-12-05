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
def lengths(mask,w):
    J=set(range(5)); K={i for i in range(13) if mask>>i&1}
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
def verify(mask,w,r):
    ls=lengths(mask,w); groups=defaultdict(list)
    for k,f in ls.items():groups[f].append(k)
    groups=list(groups.items()); A=tuple(max(abs(k[i]) for f,_ in groups for k,c in f) for i in range(3)); L=[numerator(f,A) for f,_ in groups]
    ints={(i,t):(int(r[2*(6*i+t-1)]),int(r[2*(6*i+t-1)+1])) for i in range(13) for t in range(1,7)}
    R=[range(max(ints[k][0] for k in ks),min(ints[k][1] for k in ks)+1) for f,ks in groups];C=Counter()
    F=P(x*x*z+2*x-z);T=P(x*y*z+x+y-z);U=P(y*y*z-s.Rational(2,3)*y+z/3)
    for ranks in product(*R):
        eq={strip(e) for e in equations(L,ranks)}
        assert F in eq or T in eq
        if F in eq:A2=subst(L,z,2*x,1-x*x,(x,y));t=None
        else:
            A2=subst(L,z,x+y,1-x*y,(x,y));t=y if U in eq else None
        if t is not None:
            B=subst(A2,x,y*(1-3*y*y),1+5*y*y,(y,));g=gcd_all(equations(B,ranks),y)
            if not roots(g,y):C['univariate_equalities']+=1;continue
        else:
            B=A2; E=list({strip(P(e.as_expr())) for e in equations(B,ranks)});E=[s.Poly(e.as_expr(),x,y,domain=Q) for e in E]
            if any(e.total_degree()==0 for e in E):C['constant_after_fiber']+=1;continue
            seed=min((e for e in E if e.degree(y)>0),key=lambda e:(e.degree(y),e.total_degree(),str(e.as_expr())))
            res=lambda e:s.Poly(s.resultant(seed.as_expr(),e.as_expr(),y),x,domain=Q)
            g=gcd_all((res(e) for e in E if e!=seed),x);assert not g.is_zero;t=x
        # Only use singleton cross-component quartets, all ranks represented by lengths.
        fixed=ints.copy();rep={}
        for (_,ks),rank,p in zip(groups,ranks,B):
            rep.setdefault(rank,p)
            for k in ks:fixed[k]=(rank,rank)
        for quad in combinations(range(13),4):
            cs=[chord(i,j) for i,j in combinations(quad,2)];rr=[fixed[k] for k in cs]
            if all(k in ls for k in cs) or any(a!=b or a not in rep for a,b in rr):continue
            if t==y:h=gram([rep[a].rem(g) if not g.is_zero else rep[a] for a,b in rr]);g=g.gcd(h)
            else:
                g2=s.Poly(g.as_expr(),x,y,domain=Q);h=gram([rep[a].rem(g2) for a,b in rr]).rem(g2)
                if h.is_zero:continue
                g=g.gcd(res(h))
            if not roots(g,t):break
        assert not roots(g,t),(mask,w,ranks,g)
        C['univariate_gram' if t==y else 'resultant_gram']+=1
    assert sum(C.values())==prod(map(len,R));return C
if __name__=='__main__':
    raw=Path(sys.argv[1]).read_bytes();assert hashlib.sha256(raw).hexdigest()=='ebbcaf919f1842e07112f41a03c66d88735c32357160f46478440e2f8d566d54'
    selected=[];active=False
    for l in raw.decode().splitlines():
        if l.startswith('shape '):
            _,sh,_,m=l.split();mask=int(m);active=sh=='0,1,2,3,4,' and mask in (11,13)
        elif active:
            _,w,_,r=l.split();
            if len(set(w)-{'0'})==3:selected.append((mask,w,r))
    assert Counter(m for m,_,_ in selected)=={11:10,13:10}
    indices=range(20) if len(sys.argv)==2 else [int(sys.argv[2])];total=Counter()
    for i in indices:
        c=verify(*selected[i]);total.update(c);print(i,selected[i][0],selected[i][1],dict(c),flush=True)
    print('TOTAL',dict(total),flush=True)
    if len(sys.argv)==2:assert total=={'constant_after_fiber':20,'univariate_equalities':14,'univariate_gram':10,'resultant_gram':10}
