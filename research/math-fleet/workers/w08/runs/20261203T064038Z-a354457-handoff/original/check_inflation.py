from collections import Counter
from itertools import combinations,product
from time import monotonic
start=monotonic()
box=tuple(product(range(4),range(3)))
counts=Counter()
def bump(x,i):return tuple(v+(j==i) for j,v in enumerate(x))
def mass(s):return tuple(map(sum,zip(*s)))
for n in (2,3,4):
    for union_ in combinations(box,2*n):
        u=frozenset(union_)
        for row in combinations(union_,n):
            a=frozenset(row);b=u-a
            ma,mb=mass(a),mass(b)
            for i in (0,1):
                counts['coord states']+=1
                sa=[x for x in a if bump(x,i) not in u]
                sb=[x for x in b if bump(x,i) not in u]
                cross=[x for x in a if bump(x,i) in b]
                if not sa and not any(bump(x,i)!=t for x in cross for t in sb):
                    assert len(sb)==len(cross)==1
                    assert ma[i]-mb[i]==n*(n-2)
                    counts['unique terminal obstructions']+=1
                if ma[i]>=mb[i]: continue
                delta=tuple(j==i for j in range(2))
                if sa:
                    x=sa[0];na=(a-{x})|{bump(x,i)};nb=b
                    counts['deficit direct']+=1
                else:
                    x,t=next((x,t) for x in cross for t in sb if bump(x,i)!=t)
                    y=bump(x,i);na=(a-{x})|{y};nb=(b-{y,t})|{x,bump(t,i)}
                    counts['deficit switches']+=1
                assert len(na)==len(nb)==n and na.isdisjoint(nb)
                assert mass(na)==tuple(x+y for x,y in zip(ma,delta))
                assert mass(nb)==mb
print(dict(counts),'runtime',round(monotonic()-start,2))
