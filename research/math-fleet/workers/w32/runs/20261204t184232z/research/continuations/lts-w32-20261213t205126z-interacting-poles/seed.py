import itertools as it, math, json, hashlib
from collections import Counter
import sympy as sp

# Independent explicit construction of two genuinely different cubic maps.
x,u,v=sp.symbols('x u v')
U=[2*x**3-3356*x-27864,2*x**3+4152*x-42880]
V=[2*x*x+403*x+3346,2*x*x+403*x-4162]
anchors=[(-1,1),(-2,2),(-10,12),(-16,18)]
Q=[(x-a)*(x-b) for a,b in anchors]
S=[sp.prod(Q[k] for k in range(4) if k!=j) for j in range(4)]
D=[sp.cancel((a.subs(x,u)*b.subs(x,v)-a.subs(x,v)*b.subs(x,u))/(u-v)) for a,b in zip(U,V)]
res=sp.resultant(*D,v)
assert sp.expand(res-3607684096*sp.prod(u-a for ab in anchors for a in ab))==0
assert all(sp.gcd(a,b)==1 for a,b in zip(U,V))
assert all(a.subs(x,c)*b.subs(x,d)==a.subs(x,d)*b.subs(x,c) for a,b in zip(U,V) for c,d in anchors)
words=[]
for sig in it.product([-1,1],repeat=2):
    F=sp.expand(168*sp.prod(U[j]+sp.I*sig[j]*V[j] for j in range(2)))
    ds=[sp.simplify(F.subs(x,a)/S[j].subs(x,a)) for j,(a,b) in enumerate(anchors)]
    assert sp.expand(F-sum(d*p for d,p in zip(ds,S)))==0
    words.append([(int(sp.re(d)),int(sp.im(d))) for d in ds])
    assert all(d==sp.re(d)+sp.I*sp.im(d) and sp.re(d).is_Integer and sp.im(d).is_Integer for d in ds)
for j in range(4):
    local=[w[j] for w in words]
    assert len(set(local))==4 and all(a or b for a,b in local)
    assert not set(local)&{(-a,-b) for a,b in local}
    assert len({a*a+b*b for a,b in local})==1
# The two phase-ratio maps cannot be related by a fractional-linear transform.
assert sp.Matrix([[sp.expand(p).coeff(x,k) for p in [U[0]*U[1],U[0]*V[1],V[0]*U[1],V[0]*V[1]]] for k in range(7)]).rank()==4

def crt(a,m,b,p):
    return a+m*((b-a)*pow(m,-1,p)%p),m*p

def add(a,b): return a[0]+b[0],a[1]+b[1]
def sub(a,b): return a[0]-b[0],a[1]-b[1]
def norm(a): return a[0]**2+a[1]**2

def palette(A,B):
    assert len(A)==len(B) and len(set(A+B))==len(A)+len(B)
    vals=set(); hist=[]
    for AA,BB in [(A,B),(B,A)]:
        h=Counter()
        for a in AA:
            c=Counter(norm(sub(a,b)) for b in BB)
            vals.update(c); h[max(c.values())]+=1
        hist.append(sorted(h.items()))
    return dict(n=len(A),K=len(vals),max_hist=hist,gcd=math.gcd(*vals),digest=hashlib.sha256(('\n'.join(map(str,sorted(vals)))+'\n').encode()).hexdigest())

def calc(ab):
    roots=sum([list(p) for p in ab],[])
    assert len(set(roots))==8
    M=math.lcm(*range(1,max(roots)-min(roots)+1))
    primes=[101,257,521,1009]
    assert all(p%4==1 and sp.isprime(p) and M%p for p in primes)
    a,m=1,M
    for (r,s),p in zip(ab,primes): a,m=crt(a,m,M*r,p)
    # Moderate height: actual integer palettes, not a generic norm-polynomial claim.
    T=int(a+m*(2+max(roots)))
    qs=[(T-M*r)*(T-M*s) for r,s in ab]; P=math.prod(qs); w=[P//q for q in qs]
    assert all(math.gcd(a,b)==1 for a,b in it.combinations(qs,2))
    assert all(q%p==0 and all(z%p for z in qs if z!=q) for q,p in zip(qs,primes))
    assert all(q>4*max(abs(t) for a in words for d in a for t in d) for q in qs)
    def phi(d): return tuple(sum(z*c[k] for z,c in zip(w,d)) for k in range(2))
    targets=[phi(d) for d in words]; t=(w[0],0)
    A=[(0,0)]+[sub(t,z) for z in targets]+[(0,z) for z in w[1:]]
    C=targets+[(z,0) for z in w]
    core=palette([(-a,-b) for a,b in targets],targets)
    sparse=palette(A,C)
    s0=Counter(norm(z) for z in targets); s1=Counter(norm(sub(t,z)) for z in A[1:5])
    sparse['selected']=[max(s0.values()),max(s1.values())]
    assert sparse['gcd']==1 and all(w[j]%primes[j] for j in range(4))
    L=[[(0,0),(1,0)]+[d[j] for d in words] for j in range(4)]
    A=[]; C=[]
    for idx in it.product(range(6),repeat=4):
        d=[L[j][i] for j,i in enumerate(idx)]
        parity=sum(i if i<2 else ((i-2)%2)^(j==0) for j,i in enumerate(idx))%2
        (C if parity else A).append(phi(d))
    assert max(abs(a)+abs(b) for a,b in A+C)<P
    full=palette(A,C)
    full['selected']=max(Counter(norm(z) for z in targets).values())
    assert full['gcd']==1
    return dict(anchors=ab,sparse=sparse,core=core,full=full)

if __name__=='__main__':
    cases=[anchors,[(-1,1),(-2,2),(-10,10),(-16,16)],[(0,1),(2,3),(4,5),(6,7)]]
    out=[calc(ab) for ab in cases]
    assert out[0]['sparse']['selected']==[4,4] and out[0]['full']['selected']==4
    assert out[0]['core']['K']==5
    print(json.dumps(dict(words=words,cases=out),separators=(',',':')))
