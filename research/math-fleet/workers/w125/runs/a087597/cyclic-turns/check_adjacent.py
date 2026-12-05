"""Check the adjacent-rise theorem and the pointed-word count."""
from itertools import product
from math import comb, gcd, isqrt
from fractions import Fraction
import json


def period_ten(modulus):
    assert gcd(modulus,10) == 1
    residue = 10 % modulus
    count = 1
    while residue != 1:
        residue = 10*residue % modulus
        count += 1
    return count


def accepted_direction(places, width):
    return (len(places) == 1 or
            len(places) == 2 and (places[1]-places[0] in {1,width-1}))


def direct(digits):
    width = len(digits)
    # Read little endian. All comparisons include the seam.
    weighted = [(digits[i]-digits[(i+1)%width],10**i) for i in range(width)]
    up = [i for i,(change,_) in enumerate(weighted) if change > 0]
    down = [i for i,(change,_) in enumerate(weighted) if change < 0]
    covered = accepted_direction(up,width) or accepted_direction(down,width)
    if covered:
        q = 10**width-1
        u = sum(max(change,0)*place for change,place in weighted)
        v = sum(max(-change,0)*place for change,place in weighted)
        g = gcd(q,u,v)
        assert isqrt(q//g)**2 != q//g
    return covered


def pointed_count(width):
    if width < 2:
        return 0
    one = width*(comb(width+9,9)-10)
    two = (width*sum((10-h)*(h-1)*comb(width+h-3,h)
                    for h in range(2,10)) if width>=3 else 0)
    both1 = 45*width*(width-1)
    mixed = 120*width*(width-2)
    both2 = (width*max(0,width-3)*
             sum((10-h)*(h-1)**2 for h in range(2,10)))
    return 2*(one+two)-both1-2*mixed-both2


def repetitions(w):
    return sum(pointed_count(d) for d in range(2,w+1) if w%d==0)


def replay():
    jumps = [10*a+b for a in range(1,10) for b in range(1,10-a)]
    choices = sorted({g for n in jumps for g in range(7,n+1,8)
                      if n%g==0 and gcd(g,10)==1})
    assert choices == [7,23,31,63,71]
    residues = [g for g in range(1,111) if gcd(g,10)==1 and g%8==7
                and all(g%(d*d) != 0 for d in range(2,isqrt(g)+1))]
    assert residues == [7,23,31,39,47,71,79,87,103]
    assert 10**3-1 == 111*3**2
    assert (10**13-1)%(53**2) == 3*53
    p = [Fraction(comb(2*i,i),4**i) for i in range(7)]
    square = [sum(p[i]*p[k-i] for i in range(7) if 0 <= k-i < 7)
              for k in range(13)]
    assert square[:7] == [1]*7 and all(0 < x < 1 for x in square[7:])
    assert all((1024*x).denominator == 1 for x in p) and 1024*p[-1] == 231
    counts = {}
    for w in range(1,6):
        n = sum(direct(word) for word in product(range(10),repeat=w))
        assert n == pointed_count(w)
        counts[str(w)] = n
    for w in range(3,1201):
        q=10**w-1
        assert all(q%g or isqrt(q//g)**2 != q//g for g in residues)
    return dict(possible_adjacent_divisors=choices,global_squarefree_candidates_below_111=residues,
                orders={str(p):period_ten(p) for p in (7,13,23,29,31,47,71,79,103)},
                direct_width_counts=counts,
                including_repetitions={str(w):repetitions(w) for w in (10,101,200,1000)})


if __name__ == '__main__':
    print(json.dumps(replay(),sort_keys=True,indent=2))
