import sys
sys.set_int_max_str_digits(0)
import itertools, json, math
from sympy import isprime, sqrt_mod

def mul(u,v):
    a,b=u; c,d=v
    return a*c-b*d,a*d+b*c

def plus(u,v): return u[0]+v[0],u[1]+v[1]
def minus(u,v): return u[0]-v[0],u[1]-v[1]
def conjugate(u): return u[0],-u[1]
def times(k,u): return k*u[0],k*u[1]
def N(u): return u[0]**2+u[1]**2
def L1(u): return abs(u[0])+abs(u[1])
def product(us):
    v=(1,0)
    for u in us: v=mul(v,u)
    return v

def setup(b, B, high):
    nodes=[(j,j*j+1) for j in range(1,b+1)]
    M=math.lcm(2,*(N(minus(x,y)) for x,y in itertools.combinations(nodes,2)),*(N(minus(x,conjugate(y))) for x in nodes for y in nodes))
    t=1; m=M; ps=[]
    for j,(x,y) in enumerate(nodes):
        p=(1009 if j<(b+1)//2 else 100003)+200*j
        while p%4!=1 or not isprime(p) or M%p==0 or p in ps: p+=1
        r=min(sqrt_mod(-1,p,all_roots=True))
        t+=((M*(x+r*y)-t)*pow(m,-1,p)%p)*m
        m*=p; ps.append(p)
    C=b*B*math.prod(1+L1(z) for z in nodes)
    bound=M*(max(map(L1,nodes))+2)+100*b*B
    if high: bound=max(bound,M*(2+2*C*C))
    if t<=bound: t+=((bound-t)//m+1)*m
    gs=[minus((t,0),times(M,z)) for z in nodes]
    G=product(gs); P=N(G)
    ws=[]
    for x,p in zip(gs,ps):
        assert N(x)%p==0 and math.gcd(*x)==1
        q=mul(G,conjugate(x)); n=N(x)
        assert q[0]%n==q[1]%n==0
        ws.append((q[0]//n,q[1]//n))
    assert all(math.gcd(N(x),N(y))==1 for x,y in itertools.combinations(gs,2))
    return nodes,M,t,ps,ws,P,C

def measure(A,B,P,witness):
    assert len(A)==len(B)==len(set(A))==len(set(B)) and not set(A)&set(B)
    palette=set(); pins=[]
    for x,y in A:
        ds=[(x-u)**2+(y-v)**2 for u,v in B]
        palette.update(ds)
        from collections import Counter
        pins.append(max(Counter(ds).values()))
    h=0
    for L in sorted(palette): h=(1000003*h+L)%((1<<127)-1)
    d=math.gcd(*palette)
    assert d==1 and max(map(N,A+B))<P
    return dict(n=len(A),K=len(palette),edges=len(A)*len(B),hash=str(h),min=str(min(palette)),max=str(max(palette)),gcd=str(d),subperiod=True,max_pin_A=max(pins),min_pin_A=min(pins),witness=witness)

def triangle(b,high):
    _,M,t,ps,ws,P,C=setup(b,2,high)
    A=[];B=[]
    for word in itertools.product(range(3),repeat=b):
        x=y=0
        for (u,v),d in zip(ws,word):
            if d==1: x+=u;y+=v
            elif d==2: x-=v;y+=u
        (B if sum(d!=0 for d in word)%2 else A).append((x,y))
    (A if len(A)>len(B) else B).pop()
    return dict(family='triangle',b=b,high=high,T=str(t),primes=list(map(str,ps)),**measure(A,B,P,0))

def switches(b):
    nodes=[(j,j*j+1) for j in range(1,b+1)]
    roots=[(b+1+j,j+2) for j in range(1,b)]
    den=[product(minus(z,w) for w in nodes if w!=z) for z in nodes]
    D=8*math.prod(map(N,den)); Bmax=3
    patterns=[]; words=[]
    for signs in itertools.product([False,True],repeat=b-1):
        rr=[conjugate(z) if s else z for z,s in zip(roots,signs)]
        word=[]
        for z,d in zip(nodes,den):
            q=times(D//N(d),mul(product(minus(z,w) for w in rr),conjugate(d)))
            assert all(x%8==0 for x in q) and N(q)>0
            Bmax=max(Bmax,L1(q));word.append(q)
        patterns.append(rr);words.append(word)
    _,M,t,ps,ws,P,C=setup(b,4*Bmax,True)
    V=[]
    for rr,word in zip(patterns,words):
        # Independent evaluation of the monic polynomial, not the interpolation sum.
        v=times(D,product(minus((t,0),times(M,z)) for z in rr))
        check=(0,0)
        for w,d in zip(ws,word):check=plus(check,mul(w,d))
        assert v==check
        V.append(v)
    assert len(set(V))==2**(b-1) and len(set(map(N,V)))==1
    target=times(3,ws[0]);B=V+ws+[target];A=[minus(target,z) for z in B]
    return dict(family='switch',b=b,high=True,T=str(t),primes=list(map(str,ps)),**measure(A,B,P,len(V)))

def main():
    out=[triangle(b,h) for b in range(2,8) for h in [False,True]]+[switches(b) for b in range(3,10)]
    print(json.dumps(out,separators=(',',':')))
if __name__=='__main__': main()
