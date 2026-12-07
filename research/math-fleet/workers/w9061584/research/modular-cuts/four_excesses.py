"""Finite support, size and abundance bounds for four of the thirteen excesses."""
from fractions import Fraction
from itertools import combinations
from math import isqrt, prod


def prime(p):
    return p >= 2 and all(p % d for d in range(2,isqrt(p)+1))


def witness(support,e):
    sums={0:()}
    values={1,3,9,27}
    for p in support:
        values.update((p,3*p,9*p,27*p))
    for d in sorted(values):
        for v,t in list(sums.items()):
            if v+d<=e:
                sums.setdefault(v+d,t+(d,))
    return sums.get(e)


def profiles(e):
    primes=[p for p in range(7,500) if prime(p)]
    small=[p for p in primes if p<=e]
    high={r:[p for p in primes if p>e and p%3==r] for r in (1,2)}
    result=[]
    for count in range(min(9,len(small))+1):
        for fixed in combinations(small,count):
            if witness(fixed,e):
                continue
            left=9-count
            for j in range(left+1):
                # Sorted representatives are componentwise lower bounds for the
                # actual primes of each residue class, with exactly nine slots.
                group=list(fixed)+high[1][:left-j]+high[2][:j]
                assert len(group)==9
                minimum=27*prod(group)
                if e%3:
                    minimum*=prod(p for p in group if p%3==2)
                if minimum>=10**21:
                    continue
                cap=Fraction(3,2)*prod(Fraction(p,p-1) for p in group)
                if cap<=2:
                    continue
                result.append((fixed,j,minimum,cap,group))
    return result


def main():
    for e in (46,58,62):
        assert not profiles(e)
        print(e,"excluded after subset-sum, size and abundance bounds")
    [(fixed,j,minimum,cap,group)]=profiles(54)
    assert fixed==(7,31) and j==3
    assert minimum==48013850941215957
    floors={}
    for p in (3,7,31):
        a=3 if p==3 else 1
        while cap*(1-Fraction(1,p**(a+1)))<=2:
            a+=1
        floors[p]=a
    assert floors=={3:6,7:3,31:2}
    assert minimum*3**3*7**2*31>=10**21
    print(54,"excluded by the three exponent lower bounds",floors)
    print("All four support certificates verified.")


if __name__=="__main__":
    main()
