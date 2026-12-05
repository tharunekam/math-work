"""Independent exact normalized-gap recursion and pair-ledger check of the B4 cutoff."""
from fractions import Fraction
from functools import lru_cache
from itertools import combinations_with_replacement
import json

R = Fraction(2, 3)


def separation(terms):
    @lru_cache(None)
    def verify(total, first_gap, remaining):
        assert total != 0
        safe = abs(total)/2
        if not remaining:
            return safe
        gap = first_gap
        power = R**gap
        result = safe
        while remaining*power > safe:
            for new_total in (total-power, total+power):
                if new_total != 0:
                    result = min(result, verify(new_total, gap, remaining-1))
            gap += 1
            power *= R
        return result
    value = verify(Fraction(1), 0, terms-1)
    return value, verify.cache_info().currsize


def main():
    c8,s8 = separation(8)
    c3,s3 = separation(3)
    assert c8 == Fraction(2975970728093, 1969541804367222465762)
    assert c3 == Fraction(1,54)
    def cutoff(c):
        n=0
        while c <= 4*R**n:
            n+=1
        return n
    N=cutoff(c8)
    assert N==54 and cutoff(c3)==14
    value=lambda i:3**i//2**i
    pairs=[(i,j,value(i)+value(j)) for i,j in combinations_with_replacement(range(21,N),2)]
    sums=sorted(s+t for i,j,s in pairs for k,l,t in pairs if j<=k)
    assert len(sums)==58905 and all(x<y for x,y in zip(sums,sums[1:]))
    left=(20,23,25,34)
    right=(26,26,31,33)
    total=sum(map(value,left))
    assert total==sum(map(value,right))==1010537 and left!=right
    print(json.dumps({'separation8':str(c8),'separation3':str(c3),
                      'memoized_states8':s8,'memoized_states3':s3,
                      'cutoffs':[N,cutoff(c3)],'distinct_ordered_by_sum':len(sums),
                      'first_sum':sums[0],'last_sum':sums[-1],
                      'preceding_collision':[left,right],'shared_sum':total},indent=2))


if __name__=='__main__':
    main()
