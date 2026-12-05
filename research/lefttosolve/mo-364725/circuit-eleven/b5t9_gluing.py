"""Replay the finite five-binary, nine-ternary overlap in the rank-eleven proof."""
from collections import Counter
from itertools import combinations

def bits(xs):
    return sum(1<<i for i in xs)


def vertices(f):
    return [i for i in range(10) if f>>i&1]


def faces(n,k):
    return [bits(t) for t in combinations(range(n),k)]


def facets(f):
    return [f^(1<<i) for i in vertices(f)]


def width(family):
    union,meet=0,(1<<10)-1
    for f in family:
        union|=f; meet&=f
    return (union^meet).bit_count()


def all_singleton_extensions():
    # Independent overcount: append any adjacent new row and singleton new
    # column to the canonical cubic square on seven varying labels, in either
    # dual orientation, with every possible number of common vertices.
    r0=[41,49,52,74,82,84,100,104]
    c0=[116,53,57,86,90,105,106,108]
    data=Counter()
    for lower,upper in ((r0,c0),([127^c for c in c0],[127^r for r in r0])):
        for h in range(4):
            core=bits(range(7,7+h))
            rr={r|core for r in lower}
            cc={c|core for c in upper}
            candidates={r for c in cc for r in facets(c)}-rr
            for r in candidates:
                for x in range(10):
                    if r>>x&1: continue
                    c=r|1<<x
                    if c in cc or any(s&c==s for s in rr): continue
                    w=width(rr|cc|{r,c})
                    assert w<=9
                    data[w]+=1
    return data


def binary_gluing():
    # H0=012, H1=123 are the two ordered high chambers.
    tab=Counter()
    for k in range(2,8):
        core=bits(range(5,5+k-2))
        C=[bits((i%5,(i+1)%5,(i+2)%5))|core for i in range(5)]
        R=[C[i]&C[(i+1)%5] for i in range(5)]
        H=C[0]
        shared_change=C[0]^C[1]
        allowed={r for r in faces(10,k) if sum(r&c==r for c in C)%2==0}
        for intersection in range(32):
            if intersection.bit_count()>4 or shared_change&~intersection:
                continue
            possible={r for r in R if (H^r)&~intersection==0}
            if len(possible)<3: continue
            assert intersection==bits((0,1,2,3))
            assert possible=={bits((0,1))|core,bits((1,2))|core,bits((2,3))|core}
            no4=[r for r in allowed if not r&(1<<4)]
            rhs=[(r,c) for r in no4 for c in C[2:] if r&c==r]
            assert set(rhs)=={(bits((0,1))|core,C[4]),(bits((2,3))|core,C[2])}
            tab[k]+=1
    assert list(tab.items())==[(k,1) for k in range(2,8)]
    return tab


if __name__=='__main__':
    print('overcount of sparse cubic nine-squares by varying width',
          sorted(all_singleton_extensions().items()))
    print('unique binary overlap per physical lower grade',sorted(binary_gluing().items()))
    cofactors=range(-3,4)
    print('max possible weight on a ternary chamber after two-row expansion',
          max(abs(a+b) for a in cofactors for b in cofactors))
