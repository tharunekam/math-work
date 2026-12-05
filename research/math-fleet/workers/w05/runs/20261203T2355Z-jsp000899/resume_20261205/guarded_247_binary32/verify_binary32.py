"""Independent exact certificate verifier for three residual (2,4,7) binary graph blocks."""
from collections import Counter, defaultdict, deque
from itertools import combinations, product
from functools import lru_cache
from math import comb, prod
from pathlib import Path
from zipfile import ZipFile
import hashlib, json, sympy as S
x,y=S.symbols('x y'); V=(x,y); P=lambda e:S.Poly(e,*V,domain=S.QQ)
ROOT=Path('/mnt/data'); Z=P(0); O=P(1)

def parse(s):
    for line in s.splitlines():
        if line.startswith('shape '):
            _,j,_,m=line.split(); key=(j,int(m)); continue
        if line.startswith('word '):
            _,w,_,r=line.split(); yield key,w,r

def path_lengths(key,w):
    j,m=key; J=set(map(int,j.rstrip(',').split(','))); K={i for i in range(13) if m>>i&1}; N=13
    adj=[set() for _ in range(N)]
    for a in range(N):
        for shift,valid in [(6,(a-6)%N not in J),(5,a in J-K)]:
            if valid:
                b=(a+shift)%N;adj[a].add(b);adj[b].add(a)
    ns=[sorted(row,key=lambda b:(b-a)%N) for a,row in enumerate(adj)]
    labels=sorted(set(w)-{'0'}); assert len(labels)==2
    def turn(a,b,c):
        u,v=ns[b].index(a),ns[b].index(c)
        t=[0,0]
        for h in range(min(u,v),max(u,v)):
            t[labels.index(w[ns[b][h]])]+=1 if v>u else -1
        return tuple(t)
    out={}
    for a,b in combinations(range(N),2):
        todo=deque([(a,)]); seen={a}; path=None
        while todo:
            p=todo.popleft()
            if p[-1]==b:path=p;break
            for c in adj[p[-1]]-seen:seen.add(c);todo.append(p+(c,))
        if path is None:continue
        k=len(path)-1; turns=[turn(*path[i:i+3]) for i in range(k-1)]
        coeff=Counter({(0,0):k})
        for i in range(k):
            q=[0,0]
            for h in range(i+1,k):
                q=[z+t for z,t in zip(q,turns[h-1])]; key2=min(tuple(q),tuple(-z for z in q));coeff[key2]+=2*(-1)**(h-i)
        t=(a,(b-a)%N) if (b-a)%N<=6 else (b,(a-b)%N)
        out[t]=tuple(sorted((k,c) for k,c in coeff.items() if c))
    assert len(out)==28
    return out

@lru_cache(None)
def cosine_num(a,b):
    # Complex multiplication in Q[x,y][i], not a binomial multivariate Fourier expansion.
    def pair_pow(t,n):
        r,i=O,Z; u,v=O,P(t if n>=0 else -t)
        for _ in range(2*abs(n)):r,i=r*u-i*v,r*v+i*u
        return r,i
    r,i=pair_pow(x,a); s,j=pair_pow(y,b)
    return r*s-i*j

@lru_cache(None)
def value(p,A,B):return sum((c*cosine_num(i,j)*P(1+x*x)**(A-abs(i))*P(1+y*y)**(B-abs(j)) for (i,j),c in p),Z)

@lru_cache(None)
def bernstein_sign(p,hi_x,hi_y):
    """Normalized exact Bernstein coefficients on an open box. Basis strictly positive."""
    if p.is_zero:return 0
    d=p.as_dict(); M=int(p.degree(x));N=int(p.degree(y)); signs=set()
    coeff={(i,j):a*hi_x**i*hi_y**j/(comb(M,i)*comb(N,j)) for (i,j),a in d.items()}
    for k,l in product(range(M+1),range(N+1)):
        b=sum(a*comb(k,i)*comb(l,j) for (i,j),a in coeff.items() if i<=k and j<=l)
        if b:signs.add(1 if b>0 else -1)
        if len(signs)>1:return None
    return next(iter(signs))

@lru_cache(None)
def sign(p):
    s=bernstein_sign(p,S.Rational(1,4),S.Rational(3,5))
    if s is not None:return s
    # Ordered box parameterization x=u*y.
    q=P(p.as_expr().subs(x,x*y))
    s=bernstein_sign(q,S.Integer(1),S.Rational(3,5))
    if s is not None:return s
    q=P(p.as_expr().subs(y,x+(S.Rational(3,5)-x)*y))
    return bernstein_sign(q,S.Rational(1,4),S.Integer(1))

@lru_cache(None)
def factor(p):
    if p.is_zero:return 0,O
    c,fs=p.factor_list(); s=1 if c>0 else -1; unknown=O
    for f,k in fs:
        v=sign(f)
        if v is None:unknown*=f
        else:assert v!=0;s*=v**k
    return (s if unknown.total_degree()==0 else None),unknown.monic()

@lru_cache(None)
def no_root(p):
    if p.is_zero:return False
    if p.total_degree()==0:return True
    vs=[t for t in V if p.degree(t)>0]
    if len(vs)!=1:return False
    t=vs[0];hi=S.Rational(1,4) if t==x else S.Rational(3,5)
    f=S.Poly(p.as_expr(),t,domain=S.QQ).sqf_part();f=f.exquo(f.gcd(S.Poly(t*(t-hi),t,domain=S.QQ)))
    return f.degree()==0 or f.count_roots(0,hi)==0

@lru_cache(None)
def ideal(eqs):
    if any(no_root(e) for e in eqs):return True
    if len(eqs)<2:return False
    # Lexicographic elimination, followed by resultant checks; no grevlex.
    for order in (V,V[::-1]):
        gb=S.groebner([e.as_expr() for e in eqs],*order,order='lex')
        if any(no_root(P(g.as_expr())) for g in gb.polys):return True
    for a,b in combinations(eqs,2):
        if a.gcd(b).total_degree()>0:continue
        for t in V:
            if no_root(P(S.resultant(a.as_expr(),b.as_expr(),t))):return True
    return False

# The two-variable denominator of every L is shared and strictly positive.
from itertools import permutations
import sys
@lru_cache(None)
def cm(a,b,c,d,e,f):
    # This is the Cayley-Menger determinant (up to an immaterial sign), expanded
    # through three inner products from the same vertex. All quartets are planar.
    u=a+b-d;v=a+c-e;w=b+c-f
    return 8*a*b*c+2*u*v*w-2*a*w*w-2*b*v*v-2*c*u*u
Q=lambda e:S.Poly(e,x,domain=S.QQ)
q0=Q(0);hi=S.Rational(1,4)
@lru_cache(None)
def strip_uni(g):
    if g.is_zero:return g
    g=g.sqf_part();return g.exquo(g.gcd(Q(x*(4*x-1)))).monic()
@lru_cache(None)
def possible(g):return g.is_zero or (g.degree()>0 and g.count_roots(0,hi)>0)
@lru_cache(None)
def meet(g,h):return strip_uni(g.gcd(h))
@lru_cache(None)
def positive_possible(g,p):
    if p.is_zero or (not g.is_zero and p.rem(g).is_zero):return False
    if not possible(strip_uni(p)):return p.eval(hi/2)>0
    return True
@lru_cache(None)
def substitute(p,N,D,M):
    return sum((Q(c*x**i)*N**j*D**(M-j) for (i,j),c in p.terms()),q0)
@lru_cache(None)
def clean(p):
    if p.is_zero:return p
    for f in (P(x),P(y),P(y-x),P(1+x*x),P(1+y*y)):
        while p.rem(f).is_zero:p=p.exquo(f)
    return p.sqf_part().monic()
@lru_cache(None)
def res(p,q):
    if p.is_zero or q.is_zero:return q0
    if q.degree(y)==0:return strip_uni(Q(q.as_expr()))
    if p.degree(y)==0:return strip_uni(Q(p.as_expr()))
    return strip_uni(Q(S.Poly(p.as_expr(),y,x,domain=S.QQ).resultant(S.Poly(q.as_expr(),y,x,domain=S.QQ)).as_expr()))
@lru_cache(None)
def nonzero_ideal(eqs):
    if any(no_root(p) for p in eqs):return True
    if len(eqs)<2:return False
    for a,b in combinations(eqs,2):
        if a.gcd(b).total_degree()>0:continue
        if any(no_root(P(S.resultant(a.as_expr(),b.as_expr(),t))) for t in V):return True
    gb=S.groebner([e.as_expr() for e in eqs],*V,order='grevlex')
    return any(no_root(P(g.as_expr())) for g in gb.polys)
def chord(a,b):return (a,b-a) if b-a<=6 else (b,13+a-b)
def sb(p,Y):
    for q,a,b in [(p,hi,Y),(P(p.as_expr().subs(x,x*y)),S.Integer(1),Y),(P(p.as_expr().subs(y,x+(Y-x)*y)),hi,S.Integer(1))]:
        s=bernstein_sign(q,a,b)
        if s is not None:return s
    return None

def read_witnesses(path):
    out={};key=None
    for row in Path(path).read_text().splitlines():
        if ',' in row.split()[0]:j,m=row.split();key=(j,int(m));continue
        w,*a=row.split();assert (key,w) not in out;rec={}
        for token in a:
            r,v=token.split('=');rs=tuple(int(k,16) for k in r);assert rs not in rec;rec[rs]=v
        out[key,w]=rec
    return out

def verify_word(key,w,r,records):
    d=path_lengths(key,w);gs=defaultdict(list)
    for k,v in d.items():gs[v].append(k)
    gs=list(gs.items());A=max(abs(k[0]) for f,_ in gs for k,c in f);B=max(abs(k[1]) for f,_ in gs for k,c in f)
    L=[value(f,A,B) for f,_ in gs]
    ints={(i,t):(int(r[2*(6*i+t-1)]),int(r[2*(6*i+t-1)+1])) for i in range(13) for t in range(1,7)}
    ranges=[range(max(ints[k][0] for k in cs),min(ints[k][1] for k in cs)+1) for _,cs in gs]
    assert set(product(*ranges))==set(records),(key,w,'incomplete witness coverage')
    diff={(i,j):L[i]-L[j] for i in range(len(L)) for j in range(i)}
    # Cancel only the common positive denominator. This makes sign checks on
    # differences independent of their shared scaling in the mixed determinants.
    ds=(1+x*x)**A*(1+y*y)**B
    delta={k:P(S.cancel(p.as_expr()/ds).as_numer_denom()[0]) for k,p in diff.items()}
    # The sign of a rational expression depends on its denominator. Sympy's
    # cancel denominator is a product of positive factors here; certify it.
    for k,p in diff.items():
        den=S.cancel(p.as_expr()/ds).as_numer_denom()[1]
        assert sign(P(den))==1
    fs={k:factor(p) for k,p in delta.items()}
    C=Counter()
    for rs,code in records.items():
        typ=code[0];arg,_,quads=code[1:].partition(':');seed=tuple(int(k,16) for k in arg);qs=[tuple(int(k,16) for k in a) for a in quads.split(',') if a]
        rep={};fixed=ints.copy()
        for (_,cs),v,rank in zip(gs,L,rs):
            rep.setdefault(rank,v)
            for k in cs:fixed[k]=(rank,rank)
        eqs={p for (i,j),(s,p) in fs.items() if rs[i]==rs[j] and not delta[i,j].is_zero}
        def opts(quad):
            assert len(quad)==4 and tuple(sorted(set(quad)))==quad
            R=[range(fixed[k][0],fixed[k][1]+1) for k in [chord(a,b) for a,b in combinations(quad,2)]]
            assert all(k in rep for o in R for k in o)
            return product(*R)
        def polys(quad):return {clean(cm(*(rep[k] for k in ranks))) for ranks in opts(quad)}
        if typ=='s':
            i,j=seed;assert i>j;sgn=sign(delta[i,j]);sgn=fs[i,j][0] if sgn is None else sgn
            assert sgn is not None and sgn!=((rs[i]>rs[j])-(rs[i]<rs[j])),(key,w,rs,code)
        elif typ=='i':
            assert nonzero_ideal(tuple(sorted(eqs,key=str))),(key,w,rs,code)
        elif typ=='l':
            i,j=seed;assert rs[i]==rs[j] and not delta[i,j].is_zero;f=fs[i,j][1];assert f.degree(y)==1
            D=Q(f.as_expr().coeff(y));N=Q(-f.as_expr().subs(y,0));assert not possible(strip_uni(D))
            g=q0
            for p in eqs:g=meet(g,substitute(p,N,D,p.degree(y)))
            R={rank:substitute(p,N,D,2*B) for rank,p in rep.items()};order=[N*D,(N-Q(x)*D)*D,(3*D-5*N)*D,R[min(R)]]+[R[b]-R[a] for a,b in zip(sorted(R),sorted(R)[1:])]
            branches={g} if possible(g) and all(positive_possible(g,p) for p in order) else set()
            for quad in qs:
                branches={h for ranks in opts(quad) for a in branches if possible(h:=meet(a,cm(*(R[k] for k in ranks)))) and all(positive_possible(h,p) for p in order)}
                if not branches:break
                if q0 in branches:branches={q0}
            assert not branches,(key,w,rs,code,branches)
        elif typ=='a':
            if len(seed)==2:
                i,j=seed;assert rs[i]==rs[j] and not delta[i,j].is_zero;p=fs[i,j][1];g=q0
                for e in eqs:g=meet(g,res(p,e))
                states={(p,g)} if possible(g) else set()
            else:
                pp=polys(seed);assert not any(p.is_zero for p in pp)
                pp={p for p in pp if sign(p) is None};states={(p,q0 if p.degree(y)>0 else strip_uni(Q(p.as_expr()))) for p in pp};states={(p,g) for p,g in states if possible(g)}
            for quad in qs:
                pp=polys(quad)
                if any(p.is_zero for p in pp):continue
                pp={p for p in pp if sign(p) is None};out=set()
                for p,g in states:
                    for q in pp:
                        # A skipped expensive constraint never rejects a branch.
                        if p.degree(y)*q.degree(y)>160 or p.total_degree()+q.total_degree()>65:out.add((p,g));continue
                        h=meet(g,res(p,q))
                        if possible(h):out.add((p,h))
                states={(p,g) for p,g in out if g.is_zero or (p,q0) not in out}
                if not states:break
            assert not states,(key,w,rs,code)
        elif typ=='g':
            # Six newly resolved residuals: the sum of seven fan angles is < pi.
            # If m of them are the larger angle, y < tan(pi/(2m)).
            Y={5:S.Rational(1,3),6:S.Rational(3,11)}[w.count('2')]
            rr=list(opts(seed));assert len(rr)==1;p=cm(*(rep[k] for k in rr[0]));assert not p.is_zero
            assert all(sb(f,Y) in (-1,1) for f,_ in p.factor_list()[1]),(key,w,rs,code)
        elif typ=='r':
            # Seventh residual: rank 2 < rank 3 forces y < 2x/(1-x^2).
            assert len(eqs)==1 and rs[2]==rs[5]==5;F=next(iter(eqs))
            assert S.cancel(rep[2].as_expr()/ds-4*y*y/(1+y*y))==0
            t=2*x/(1-x*x);n,b=S.cancel(4*t*t/(1+t*t)-rep[3].as_expr()/ds).as_numer_denom()
            assert sb(P(n),S.Rational(3,5))==1 and sb(P(b),S.Rational(3,5))==1
            G=P(S.cancel(F.as_expr().subs(y,t*y)*(1-x*x)**2))
            assert bernstein_sign(G,hi,S.Integer(1)) in (-1,1)
        else:raise AssertionError(('unknown witness type',typ))
        C[typ]+=1
    return C

if __name__=='__main__':
    raw=Path(sys.argv[1]).read_bytes();assert hashlib.sha256(raw).hexdigest()=='ebbcaf919f1842e07112f41a03c66d88735c32357160f46478440e2f8d566d54'
    witnesses=read_witnesses(sys.argv[2]);rows=[(key,w,r) for key,w,r in parse(raw.decode()) if key in {('0,1,2,3,',11),('0,1,2,4,',22),('0,1,3,',11)} and len(set(w)-{'0'})==2]
    assert len(rows)==97 and set(witnesses)=={(key,w) for key,w,r in rows}
    n=int(sys.argv[4]) if len(sys.argv)>4 else 1;idx=int(sys.argv[3]) if len(sys.argv)>3 else 0
    C=Counter()
    for k,w,r in rows[idx::n]:
        c=verify_word(k,w,r,witnesses[k,w]);C.update(c);print(k,w,dict(c),flush=True)
    print('PASS',idx,n,'words',len(rows[idx::n]),'assignments',sum(C.values()),dict(C),flush=True)
    if n==1:assert C=={'s':279,'i':195,'l':75,'a':87,'g':6,'r':1}
