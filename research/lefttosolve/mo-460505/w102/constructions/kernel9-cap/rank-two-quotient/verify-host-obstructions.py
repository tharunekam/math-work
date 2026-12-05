from itertools import product, combinations
from contextlib import redirect_stdout
from io import StringIO
with redirect_stdout(StringIO()):
    from verify import orbit, F, plus, neg, mul, power, canon, iscap, H

def label(x): return sum(a*3**i for i,a in enumerate(x))
def decode(n): return tuple(n//3**i%3 for i in range(7))
def plane(x,y,z):
    return frozenset(canon(t) for t in (x,y,z,plus(x,y),plus(x,neg(y)),plus(x,z),plus(x,neg(z)),plus(y,z),plus(y,neg(z)),plus(plus(x,y),z),plus(plus(x,y),neg(z)),plus(plus(x,neg(y)),z),plus(plus(x,neg(y)),neg(z))))
def act(x,w,b,g):
    h,r,u,t=x[:2],x[2],x[3:5],x[5:]
    h=plus(h,plus(mul(w,u),neg(mul(mul(w,w),t))))
    if b: h=plus(h,mul(power(w,3),t))
    return canon(h+((r+g*2*mul(w,power(t,3))[0])%3,)+plus(u,mul(w,t))+t)
W=[(0,0,[0,27,63,73,15,8,10,37,32,39,87,97],263),(0,1,[0,27,56,87,8,9,17,36,65,96,32,41],261),(1,1,[0,27,59,84,7,10,17,37,66,94,35,42],263)]
P={canon(x) for x in product(range(3),repeat=7) if any(x)}
assert len(P)==1093
for b,g,indices,n in W:
    base={x for i in indices for x in orbit(i,b,g)}
    assert len(base)==108 and iscap(list(base))
    assert all({act(x,w,b,g) for x in base}==base for w in F)
    avail=[h for h in H if iscap(list(base)+[h])]
    quads=[q for q in combinations(avail,4) if iscap(list(q))]
    assert len(quads)==9
    x=canon(decode(n))
    for q in quads:
        S=base|set(q); assert len(S)==112 and x not in S and iscap(list(S))
        assert all({act(y,w,b,g) for y in S}==S for w in F)
        covered={z for a,c in combinations(S,2) for z in (canon(plus(a,c)),canon(plus(a,neg(c))))}
        assert P<=covered|S
        hosts=set()
        for a,c in combinations(S,2):
            L=plane(x,a,c)
            if len(L)==13 and len(L&S)==4: hosts.add(L)
        assert len(hosts)==55
        for L in hosts:
            O={frozenset(act(y,w,b,g) for y in L) for w in F}
            assert all(len(k-S)==9 for k in O)
            assert len(set().union(*(k-S for k in O)))<9*len(O)
    print(b,g,'quadrangles',len(quads),'witness',n,'rejected hosts per cap',55,'all complete caps')
