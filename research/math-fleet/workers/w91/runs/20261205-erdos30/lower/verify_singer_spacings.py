"""Check the spacing bound directly on cyclic perfect difference sets."""
from itertools import combinations
from math import comb, isqrt
import json


def triangular_inverse(h):
    """Smallest s with binom(s+1,2) >= h."""
    s = (isqrt(8*h + 1) - 1) // 2
    return s if s*(s+1) >= 2*h else s + 1


def bound(r):
    k = r + 1
    v = r*k + 1
    m = r//2
    j = (isqrt(8*m+1)-1)//2
    total = j*(j+1)*(2*j+1)//6 + (j+1)*(m-j*(j+1)//2)
    assert total == sum(triangular_inverse(h) for h in range(1, m+1))
    return (v + comb(k,2) + total + k-1)//k


def is_perfect(marks, v):
    return len({(b-a) % v for a in marks for b in marks if a != b}) == v-1


def check(marks, r):
    k, v = r+1, r*(r+1)+1
    assert len(marks) == k and len(set(marks)) == k and is_perfect(marks, v)
    marks = sorted(marks)
    gaps = [b-a for a,b in zip(marks,marks[1:] + [marks[0]+v])]
    largest = max(gaps)
    assert len(set(gaps)) == k and sum(gaps) == v and largest >= bound(r)
    threshold = largest-k+1
    short = 0
    for h in range(1, threshold):
        count = sum(g <= h for g in gaps)
        assert count*(count+1) >= 2*h
        short += count
    assert short <= k*largest - comb(k,2) - v
    return largest


def quotient_plane(r):
    """Generate a candidate by a projective linear recurrence; certify it by all differences."""
    v = r*(r+1)+1
    for a in range(1,r):
        for b in range(r):
            x,y,z = 1,0,0
            marks = []
            for j in range(v):
                if z == 0:
                    marks.append(j)
                x,y,z = a*z % r,(x+b*z) % r,y
                if y == 0 and z == 0:
                    break
            if j == v-1 and len(marks) == r+1 and is_perfect(marks,v):
                return marks
    raise AssertionError('candidate enumeration produced no perfect difference set')


def main():
    exhaustive = {}
    for r in range(2,6):
        k,v = r+1,r*(r+1)+1
        valid = 0
        for tail in combinations(range(1,v),k-1):
            marks=(0,)+tail
            if is_perfect(marks,v):
                check(marks,r)
                valid+=1
        assert valid
        exhaustive[r] = valid
    sampled = {}
    for r in [7,11,13,19,31,47,73,97,127,199]:
        marks = quotient_plane(r)
        sampled[r] = {'guaranteed_spacing':bound(r),'actual_spacing':check(marks,r)}
    print(json.dumps({'all_normalized_perfect_sets':exhaustive,'prime_order_examples':sampled},
                     indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
