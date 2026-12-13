import itertools as it, math, json
from functools import reduce

def conv(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): c[i+j]+=x*y
    return c

def calc(b,q):
    # All primes up to 2b divide M; hence differences of anchors have no other primes.
    M=math.lcm(*range(1,2*b+1))
    Qpoly=[[M*(2*j)*M*(2*j+1),M*(4*j+1),1] for j in range(b)]
    basis=[reduce(conv,(Qpoly[k] for k in range(b) if k!=j),[1]) for j in range(b)]
    pairs=list(it.combinations_with_replacement(range(b),2))
    bp=[conv(basis[i],basis[j]) for i,j in pairs]
    # Coefficients of every norm difference are bounded by this positive integer.
    B=4*(q-1)**2*sum(map(sum,basis))**2
    low=1+M
    high=1+M*(2+B//M)
    T=[low,high]
    Q=[[(t+M*2*j)*(t+M*(2*j+1)) for j in range(b)] for t in T]
    P=list(map(math.prod,Q)); W=[[p//x for x in z] for p,z in zip(P,Q)]
    assert all(math.gcd(x,y)==1 for z in Q for x,y in it.combinations(z,2))
    assert min(Q[0])>2*(q-1) and high>B+1
    D=list(it.product(range(1-q,q),repeat=2))
    dist=[set(),set()]; formal=set(); grams=set(); words=0
    for d in it.product(D,repeat=b):
        if sum(x+y for x,y in d)%2==0: continue
        words+=1
        g=tuple((x*u+y*v)*(1 if i==j else 2) for (i,j) in pairs for x,y in [d[i]] for u,v in [d[j]])
        grams.add(g)
        f=tuple(sum(g[k]*bp[k][j] for k in range(len(pairs))) for j in range(4*b-3))
        formal.add(f)
        for h,w in enumerate(W):
            x=sum(a*u for a,(u,v) in zip(w,d)); y=sum(a*v for a,(u,v) in zip(w,d))
            dist[h].add(x*x+y*y)
    assert len(dist[1])==len(formal)
    assert all(math.gcd(*z)==1 for z in W)
    n=q**(2*b)//2
    # direct complete mixed edges, separate physical embedding, for <=512 points per color
    direct=[]
    for h,w in enumerate(W):
        if n>512: break
        A=[]; C=[]
        for z in it.product(list(it.product(range(q),repeat=2)),repeat=b):
            x=sum(a*u for a,(u,v) in zip(w,z)); y=sum(a*v for a,(u,v) in zip(w,z))
            if q%2 and all(u==v==0 for u,v in z): continue
            (A if sum(u+v for u,v in z)%2==0 else C).append((x,y))
        assert len(A)==len(C)==n and len(set(A+C))==2*n
        vals=set(); pin=[]
        for X,Y in [(A,C),(C,A)]:
            maxmult=0
            for x,y in X:
                c={}
                for u,v in Y:
                    l=(x-u)**2+(y-v)**2; c[l]=c.get(l,0)+1
                vals.update(c); maxmult=max(maxmult,max(c.values()))
            pin.append(maxmult)
        assert vals==dist[h]
        direct.append(pin)
    assert words==((2*q-1)**(2*b)-1)//2
    return dict(b=b,q=q,n=n,words=words,gram=len(grams),formal=len(formal),actual=list(map(len,dist)),direct=direct,edges=(2*n*n if direct else 0),gcd=[math.gcd(*x) for x in dist],subperiod=all(2*(q-1)*sum(w)<p for w,p in zip(W,P)))

if __name__=='__main__':
    # Strict numerical gap used in entropy proof, certified with integers.
    assert 4**50*9**9*91**91*5**50 < 11**50*100**100
    cases=[(2,3),(3,2),(3,3),(4,2),(5,2),(3,4),(4,3)]
    print(json.dumps([calc(b,q) for b,q in cases],separators=(',',':')))
