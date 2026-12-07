"""Exact small-case checks for IndependentDigitDefectLift.md, not a proof checker."""
from collections import Counter, defaultdict
from itertools import combinations_with_replacement, product
from random import Random
from math import comb

rng = Random(41)
counts = Counter()

def triples(a):
    return [sum(a[i] for i in t) for t in combinations_with_replacement(range(len(a)),3)]

def b3(a):
    ts = triples(a)
    return len(ts)==len(set(ts))

def grow(n):
    a=[0]
    while len(a)<n:
        x=a[-1]+rng.randrange(1,12)
        while not b3(a+[x]):
            x+=1
        a.append(x)
    return a

def forms(n,signs):
    V=set()
    for t in product(range(n),repeat=len(signs)):
        v=[0]*n
        for i,s in zip(t,signs):v[i]+=s
        V.add(tuple(v))
    return sorted(V)

def dot(v,a):return sum(x*y for x,y in zip(v,a))
def sub(v,w):return tuple(x-y for x,y in zip(v,w))

def basis(rows,p):
    B={}; idx=[]
    for j,row in enumerate(rows):
        v=[x%p for x in row]
        for k,w in sorted(B.items()):
            if v[k]:
                f=v[k]
                v=[(x-f*y)%p for x,y in zip(v,w)]
        k=next((i for i,x in enumerate(v) if x),None)
        if k is not None:
            inv=pow(v[k],-1,p)
            B[k]=[(x*inv)%p for x in v]
            idx.append(j)
    return idx

def graph(a,vs,H):
    order=sorted(vs,key=lambda v:dot(v,a))
    assert len(set(dot(v,a) for v in vs))==len(vs)
    edges=[]
    for v,w in zip(order,order[1:]):
        h=dot(sub(w,v),a)
        if h<=H:edges.append((h,sub(w,v)))
    return order,edges

# Direct order, exact recovery, graph equality, true B3 lift.
rows=[grow(n) for n in range(2,10) for _ in range(3)]
rows.append([0,4,5,23,44,55,169,267,462,614,824,1056,1347,1719,2074])
for a in rows:
    assert b3(a)
    n=len(a)
    for p in [2,3,5,7,11]:
        L=6*p
        for _ in range(2):
            z=[rng.randrange(p) for i in a]
            b=[L*x+y for x,y in zip(a,z)]
            assert b3(b) and all(x<y for x,y in zip(b,b[1:]))
            counts['B3_lifts']+=1
            for signs in [(1,), (1,1), (1,-1),(1,1,1),(1,1,-1),(1,-1,-1)]:
                vs=forms(n,signs)
                # All consecutive differences and independently sampled arbitrary pairs.
                order=sorted(vs,key=lambda v:dot(v,a))
                assert order==sorted(vs,key=lambda v:dot(v,b))
                pairs=list(zip(order,order[1:]))
                pairs += [(rng.choice(vs),rng.choice(vs)) for _ in range(40)]
                for v,w in pairs:
                    delta=sub(w,v); h=dot(delta,a); hb=dot(delta,b)
                    assert abs(hb-L*h)<=3*(p-1)
                    assert (hb+L//2)//L==h
                    assert hb%p==dot(delta,z)%p
                    counts['recovered_differences']+=1
                for H in [1,3,10,30,100]:
                    _,g=graph(a,vs,H); _,gb=graph(b,vs,L*H+3*(p-1))
                    assert [(h,v) for h,v in g]==[((h+L//2)//L,v) for h,v in gb]
                    counts['skeletons']+=1

# Exhaust exact digit words, verify image uniformity and pivot independence,
# class rank, graph component bound, and palette counting.
for n in range(2,7):
    for _ in range(2):
        a=grow(n)
        for signs in [(1,1,1),(1,1,-1)]:
            vs=forms(n,signs)
            for H in [1,4,16,64,256]:
                _,g=graph(a,vs,H)
                C=len(vs)-len(g)
                assert C<=1+(max(dot(v,a) for v in vs)-min(dot(v,a) for v in vs))//(H+1)
                M=[v for h,v in g]
                classes=defaultdict(list)
                for h,v in g:classes[h].append(v)
                for p in [2,3,5]:
                    piv=basis(M,p); r=len(piv)
                    assert sum(len(basis(x,p)) for x in classes.values())>=r
                    if signs==(1,1,1):
                        d=n-r-1
                        assert d>=0 and sum(comb(d,k) for k in range(min(3,d)+1))<=C
                    # Large cases still test actual full and class pivot laws via projection.
                    words=Counter(); full=Counter(); class_words={h:Counter() for h in classes}
                    cp={h:basis(x,p) for h,x in classes.items()}
                    # Use pivot rows, then compute full map via independently checked rank.
                    for z in product(range(p),repeat=n):
                        w=tuple(dot(M[j],z)%p for j in piv)
                        words[w]+=1
                        if n<=4:
                            full[tuple(dot(v,z)%p for v in M)]+=1
                        for h,x in classes.items():
                            if n<=4 or h==min(classes):
                                class_words[h][tuple(dot(x[j],z)%p for j in cp[h])]+=1
                        counts['digit_words']+=1
                    assert len(words)==p**r and set(words.values())=={p**(n-r)}
                    if n<=4: assert len(full)==p**r and set(full.values())=={p**(n-r)}
                    for h,ws in class_words.items():
                        if ws:
                            rc=len(cp[h]);assert len(ws)==p**rc and set(ws.values())=={p**(n-rc)}
                            counts['class_image_laws']+=1
                    for K in range(1,p):
                        fixed=sum(m for w,m in words.items() if all(x<K for x in w))
                        anyp=sum(m for w,m in words.items() if len(set(w))<=K)
                        assert fixed==K**r*p**(n-r)
                        assert anyp<=comb(p,K)*K**r*p**(n-r)
                        counts['palette_bounds']+=1
                    counts['joint_image_laws']+=1
print('PASS',dict(counts))
