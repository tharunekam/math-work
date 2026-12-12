"""Independent primitive integral Cartesian replay of rational translate tiles."""
from math import gcd, isqrt, prod
from itertools import product
import json

def prime_block(start, count):
    out = []
    for p in range(start, start+10000, 4):
        if all(p%d for d in range(2, isqrt(p)+1)):
            out.append(p)
            if len(out) == count: return out
    raise AssertionError('short block')

def mul(z,w):
    a,b=z; c,d=w
    return a*c-b*d, a*d+b*c

def conj(z): return z[0],-z[1]
def norm(z): return z[0]**2+z[1]**2
def div(z,w):
    a,b=mul(z,conj(w)); n=norm(w)
    assert a%n==b%n==0
    return a//n,b//n

def rep(p):
    return next((a,isqrt(p-a*a)) for a in range(1,isqrt(p)+1)
                if a*a+isqrt(p-a*a)**2==p)

def main():
    low=prime_block(5,64); high=prime_block(10009,64)
    alphas=[mul(rep(p),rep(q)) for p,q in zip(low,high)]
    cases=[]; edges=0
    expected=[(49,49,49),(97,141,100),(253,397,256),(433,721,441),
              (481,781,484),(1281,2289,1296),(2017,3961,2025),
              (3121,6385,3136),(6049,11629,6084),(5761,12529,5776),
              (18433,36801,18496)]
    for idx,(m,k) in enumerate([(4,1),(4,2),(6,2),(6,3),(8,2),(8,4),
                               (12,3),(12,4),(12,6),(16,4),(16,8)]):
        g=k*k; s=m//k; n=m*m
        centers=list(product(range(1,m+1),repeat=2))
        G=(1,0)
        for a in alphas[:g]: G=mul(G,a)
        Q=norm(G)
        assert Q==prod(low[i]*high[i] for i in range(g))
        A=[mul(conj(G),c) for c in centers]
        shifts=[mul(div(conj(G),conj(a)),a) for a in alphas[:g]]
        assert all(norm(z)==Q for z in shifts)
        results={}
        for mi,mode in enumerate(('tile','interleave','reflected')):
            B=[]
            for x,y in centers:
                j=((x-1)%k)*k+(y-1)%k if mode=='interleave' else ((x-1)//s)*k+(y-1)//s
                X,Y=mul(conj(G),(x,y)); u,v=shifts[j]
                sign=-1 if mode=='reflected' else 1
                B.append((sign*(X+u),sign*(Y+v),j))
            assert len(set(A))==len(set((x,y) for x,y,j in B))==n
            assert set(A).isdisjoint((x,y) for x,y,j in B)
            assert max(norm(z) for z in A)<Q*Q
            assert max(norm((x,y)) for x,y,j in B)<Q*Q
            labels=set(); group_labels=[set() for _ in range(g)]; pin_counts=[]
            content=0; int_edges=0
            for X,Y in A:
                pin=set()
                for x,y,j in B:
                    d=(X-x)**2+(Y-y)**2
                    assert d>0
                    labels.add(d); group_labels[j].add(d); pin.add(d)
                    content=gcd(content,d); int_edges+=d%Q==0; edges+=1
                pin_counts.append(len(pin))
            side=2*m-k if mode=='interleave' else m+s-1
            assert len(labels)==expected[idx][mi]
            assert all(len(z)==side*side for z in group_labels)
            assert content==1 and min(pin_counts)==max(pin_counts)==n
            assert int_edges==(0 if mode=='reflected' else n)
            results[mode]=dict(K=len(labels),integerEdges=int_edges,minPin=min(pin_counts),
                               maxPin=max(pin_counts),primitiveGcd=str(content),
                               groupPalette=side*side,effectiveSubperiod=True)
        cases.append(dict(m=m,k=k,n=n,g=g,results=results))
    print(json.dumps(dict(low=low,high=high,edges=edges,cases=cases),indent=2))

if __name__=='__main__': main()
