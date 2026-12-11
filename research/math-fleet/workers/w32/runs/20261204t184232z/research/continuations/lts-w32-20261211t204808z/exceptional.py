"""Complete exceptional one-row split-prime directions for the fixed ternary seed."""
from itertools import product, combinations
from math import isqrt, gcd
import json, hashlib
from sympy import isprime

G = (1, 2)
P = [(3, 2), (1, 4), (5, 4)]

def mul(z, w): return (z[0]*w[0]-z[1]*w[1], z[0]*w[1]+z[1]*w[0])
def norm(z): return z[0]**2+z[1]**2
def conj(z): return (z[0], -z[1])
def gp(zs):
    z=(1,0)
    for w in zs: z=mul(z,w)
    return z

def quotient_seed():
    return [gp(t) for t in product(*[(z,mul(conj(z),conj(z)),(norm(z),0)) for z in P])]

def cells(X): return {(min(norm(x),norm(y)),max(norm(x),norm(y)),mul(x,y)) for x in X for y in X}
def polys(X):
    pc=set(); plus=set(); minus=set(); center=set()
    for r,s,z in cells(X):
        L=norm(G)*(r+s); W=mul(mul(G,G),z); x,y=W
        plus.add((L+2*x,-4*y,L-2*x)); minus.add((L+2*x,4*y,L-2*x)); center.add((L+2*x,0,L+2*x))
    assert not(plus&minus or plus&center or minus&center)
    assert len(plus)==len(minus)==len(cells(X))
    return sorted(plus|minus|center),len(center)

def directions(A,B,C):
    if C==0:
        roots=[(-A,B)] if B else []
    else:
        D=B*B-4*A*C
        if D<0 or isqrt(D)**2!=D: return []
        t=isqrt(D); roots=[(-B+t,2*C),(-B-t,2*C)]
    out=set()
    for b,a in roots:
        if a*b<=0: continue
        a,b=abs(a),abs(b);g=gcd(a,b);a//=g;b//=g
        if a%2==1 and b%2==0: out.add((a,b))
    return out

def palette(X):
    A=[mul(G,x) for x in X]; B=[(-z[0],z[1]) for z in A]
    assert len(A)==len(set(A))==len(B)==len(set(B)) and not set(A)&set(B)
    result=set(); pins=[]; gg=0
    for a in A:
        pin={(a[0]-b[0])**2+(a[1]-b[1])**2 for b in B}
        pins.append(len(pin));result.update(pin)
    for d in result:
        assert d%4==0;gg=gcd(gg,d//4)
    return len(result),min(pins),gg,max(map(norm,A+B))

def main():
    X=quotient_seed(); L,K0=polys(X); assert K0==278
    candidates=set(); pairs=0
    for u,v in combinations(L,2):
        pairs+=1;candidates.update(directions(*(a-b for a,b in zip(u,v))))
    max_p=max(map(norm,candidates));print('candidate count',len(candidates),'largest norm',max_p,flush=True)
    # Deterministic range of SymPy's primality test. Refuse to label larger values proved prime.
    assert max_p < 2**64
    forbidden={norm(G),*map(norm,P)}
    rows=[]
    for a,b in sorted(candidates,key=norm):
        p=norm((a,b))
        if p in forbidden or not isprime(p): continue
        vals={A*a*a+B*a*b+C*b*b for A,B,C in L}
        Z=[mul(x,z) for x in X for z in ((a,b),(a,-b))]
        k,mp,g,R2=palette(Z)
        assert k==len(vals)<len(L)
        period=norm(G)*p
        for q in P: period*=norm(q)
        assert R2<period*period
        rows.append(dict(p=p,a=a,b=b,K=k,loss=len(L)-k,minPin=mp,gcd=g,R2=R2,period=period))
    rows.sort(key=lambda x:(x['K'],x['p']))
    output=dict(seed_n=len(X),seed_K=K0,seed_cells=len(cells(X)),polynomials=len(L),pairs=pairs,candidates=len(candidates),max_candidate_norm=max_p,exceptional_prime_count=len(rows),rows=rows)
    print(json.dumps(output,indent=2));open('exceptional-results.json','w').write(json.dumps(output,indent=2)+'\n')
if __name__=='__main__': main()
