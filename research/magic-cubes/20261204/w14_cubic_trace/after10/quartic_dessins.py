from itertools import permutations
from collections import Counter
def mul(a,b):return tuple(a[k] for k in b)
def inv(a):return tuple(a.index(i) for i in range(len(a)))
def ty(a):
    rest=set(a);length=[]
    while rest:
        p=next(iter(rest));l=0
        while p in rest:rest.remove(p);p=a[p];l+=1
        length.append(l)
    return tuple(sorted(length))
def packet(n,it,bt):
    perms=list(permutations(range(n)));h=next(a for a in perms if ty(a)==it)
    ci=[a for a in perms if mul(a,h)==mul(h,a)]
    sols={}
    for a in perms:
        if ty(a)!=bt:continue
        b=mul(inv(a),h)
        if ty(b)!=bt:continue
        orbit={0}
        while True:
            news=orbit|{a[k] for k in orbit}|{b[k] for k in orbit}
            if news==orbit:break
            orbit=news
        if len(orbit)<n:continue
        aa=min(mul(mul(c,a),inv(c)) for c in ci)
        bb=mul(inv(aa),h);dual=min(mul(mul(c,bb),inv(c)) for c in ci)
        sols[aa]=dual
    keys=sorted(sols)
    print("n",n,"orbits",len(sols),"dual",[(keys.index(a),keys.index(b)) for a,b in sorted(sols.items())],"cycinf",h)
    for a in keys:print(a,mul(inv(a),h))
for n,it,bt in [(4,(1,3),(2,2)),(5,(1,2,2),(2,3)),(7,(1,3,3),(2,2,3))]:packet(n,it,bt)
