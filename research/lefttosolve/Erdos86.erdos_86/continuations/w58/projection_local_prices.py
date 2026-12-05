"""Exact small-cube checks for the projection and uniformization identities."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations
from math import factorial
from random import Random


def edges(n):
    return [(x,i) for i in range(n) for x in range(1<<n) if not x & (1<<i)]


def has(g,x,i):
    return (x & ~(1<<i),i) in g


def statistics(n,g):
    p=[Fraction(sum(has(g,x,i) for x in range(1<<n)),1<<n) for i in range(n)]
    v={}
    for i,j in combinations(range(n),2):
        empty=0
        for x in range(1<<n):
            if x & ((1<<i)|(1<<j)): continue
            nside=sum((has(g,x,i),has(g,x,j),has(g,x^(1<<i),j),has(g,x^(1<<j),i)))
            if nside==4:return None
            empty+=nside==0
        v[i,j]=Fraction(empty,1<<(n-2))
    return p,v


def score(p,v,price):
    return sum(p)/len(p)-price*sum(v.values())/len(v)


def enumerate_small(n):
    E=edges(n); out=[]
    for mask in range(1<<len(E)):
        g={e for j,e in enumerate(E) if mask & (1<<j)}
        stats=statistics(n,g)
        if stats is not None:out.append((g,*stats))
    return out


def restrict(g,root,axes):
    result=set()
    for x,i in edges(len(axes)):
        source=root
        for j,a in enumerate(axes):
            if x & (1<<j): source^=1<<a
        if has(g,source,axes[i]):result.add((x,i))
    return result


def check_deletions():
    families={n:enumerate_small(n) for n in (2,3)}
    checks=0
    for lam in (Fraction(-1,3),Fraction(0),Fraction(2,5)):
        c=Fraction(1,2)
        q={n:max(score(p,v,lam) for _,p,v in data) for n,data in families.items()}
        for g,p,v in families[3]:
            if score(p,v,lam)!=q[3]:continue
            for i in range(3):
                axes=tuple(j for j in range(3) if j!=i); tv=sum(v.values());tvprime=v[axes]
                delta=sum(q[2]-score(*statistics(2,restrict(g,root,axes)),lam)
                          for root in (0,1<<i))/2
                rhs=3*(q[3]-c)-2*(q[2]-c)+2*lam*(tv/2-tvprime)+2*delta
                assert p[i]-c==rhs and delta>=0
                checks+=1
    print('Exact priced projection equalities on maximizing Q3 graphs:',checks)


def majority(values):
    return sum(values)>len(values)//2


def recursive_maj(x,d):
    if not d:return x&1
    width=3**(d-1)
    return majority([recursive_maj(x>>(j*width),d-1) for j in range(3)])


def check_address():
    for d in (1,2):
        block=3**d
        value=[recursive_maj(x,d) for x in range(1<<block)]
        assert sum(value)==1<<(block-1)
        for i in range(block):
            assert sum(value[x]!=value[x^(1<<i)] for x in range(1<<block))==1<<(block-d)
        assert max(sum(value[x]!=value[x^(1<<i)] for i in range(block))
                   for x in range(1<<block))==2**d
    print('Recursive majority: all roots checked at sizes 3 and 9; balance, influence, maximum sensitivity agree.')


def iso_vertex(x,perm,shift):
    return shift ^ sum((1<<q) for i,q in enumerate(perm) if x&(1<<i))


def pattern(g,root,axes):
    sub=restrict(g,root,axes)
    return sum(1<<j for j,e in enumerate(edges(len(axes))) if e in sub)


def check_uniform_isometry():
    n=3;G={(0,0),(2,0),(1,1),(2,2),(4,1)}
    for r in range(1,4):
        tuples=list(permutations(range(n),r))
        target=Counter(pattern(G,x,A) for x in range(1<<n) for A in tuples)
        for A in tuples:
            for x in range(1<<n):
                images=Counter(pattern(G,iso_vertex(x,perm,shift),[perm[i] for i in A])
                               for perm in permutations(range(n)) for shift in range(1<<n))
                assert images==Counter({p:k*factorial(n-r) for p,k in target.items()})
    print('Every rooted ordered subcube of Q3 has the correct pattern law under a uniformly sampled cube isometry.')


def transport_test():
    n=6; rng=Random(86); E=edges(n)
    potential=[rng.randrange(2) for _ in range(1<<n)]
    G={(x,i) for x,i in E if (((x% (1<<i)).bit_count()+potential[x]+potential[x^(1<<i)])%2)
       and rng.randrange(5)!=0}
    assert statistics(n,G) is not None
    label=[int(recursive_maj(x,1))+2*int(recursive_maj(x>>3,1)) for x in range(1<<n)]
    assert set(Counter(label).values())=={16}
    perms=[rng.sample(range(n),n) for _ in range(4)]
    shifts=[rng.randrange(1<<n) for _ in range(4)]
    H=set()
    for x,i in E:
        c=label[x]
        if label[x^(1<<i)]==c and has(G,iso_vertex(x,perms[c],shifts[c]),perms[c][i]):H.add((x,i))
    assert statistics(n,H) is not None
    for x,c in enumerate(label):
        lost=sum(label[x^(1<<i)]!=c for i in range(n))
        before=sum(has(G,iso_vertex(x,perms[c],shifts[c]),i) for i in range(n))
        after=sum(has(H,x,i) for i in range(n))
        assert before-lost<=after<=before and lost<=4
    for a in range(3):
        for A in combinations(range(n),a+1):
            counts=Counter()
            for x in range(1<<n):
                corners=[x^sum(1<<A[t] for t in range(len(A)) if z&(1<<t)) for z in range(1<<len(A))]
                if all(label[w]==label[x] for w in corners):counts[label[x]]+=1
            assert all(0<=v<=16 for v in counts.values())
            assert Fraction(64-sum(counts.values()),64)<=len(A)*(1<<(len(A)-1))*Fraction(1,2)
    print(f'Q6 cell construction: {len(G)} source edges, {len(H)} retained, all 240 squares and 64 degree bounds checked.')


if __name__=='__main__':
    check_deletions();check_address();check_uniform_isometry();transport_test()
