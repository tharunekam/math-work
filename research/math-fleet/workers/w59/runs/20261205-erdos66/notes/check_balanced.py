"""Check the balanced base-four construction with exact ordered convolutions."""
from array import array
from bisect import bisect_right
from math import isqrt
import json
import sys


def binary_words(m):
    words = {0}
    for j in range(m):
        words |= {x + 4**j for x in words}
    return words


def square_rows(points, bound):
    """Base-2^32 coefficients have no carry because every row has at most |points| pairs."""
    if len(points) >= 1 << 32:
        raise ValueError("coefficient width too small")
    packed = bytearray(4*bound)
    for value in points:
        packed[4*value] = 1
    square = int.from_bytes(packed, "little")**2
    mask = (1 << (32*bound)) - 1
    rows = array("I")
    if rows.itemsize != 4:
        raise ValueError("expected 32-bit unsigned int")
    rows.frombytes((square & mask).to_bytes(4*bound, "little"))
    if sys.byteorder != "little":
        rows.byteswap()
    return rows


def check(m):
    bound = 4**m
    words = binary_words(m)
    even = [4**(j*j) for j in range(isqrt(m-1)+1)]
    odd = [2*x for x in even]
    left = {u+d for u in words for d in odd}
    right = {2*u+e for u in words for e in even}
    intersection = left & right
    shifts = sorted(d+e for d in odd for e in even)
    assert intersection == set(shifts)
    assert len(left|right) == 2*len(even)*(2**m)-len(even)**2
    assert max(left|right) < bound
    rleft, rright, runion, rintersection = (
        square_rows(s, bound) for s in (left,right,left|right,intersection))
    count = len(even)
    cutoff_hits_top = int((isqrt(m-1))**2 == m-1)
    assert (count-cutoff_hits_top)**2*bound <= sum(rleft) <= count**2*bound
    assert 3*(count-cutoff_hits_top)**2*bound <= 4*sum(rright) <= 3*count**2*bound
    mixed_mass = bound*count**2 - count*(sum(odd)+sum(even))
    overlap = sum(rleft)+sum(rright)+2*mixed_mass-sum(runion)
    assert 0 <= overlap <= 4*count**3*(2**m)
    assert max(rintersection) <= 6
    if bound > 522:
        assert rintersection[522] == 6
    exceptional_mass = exceptional_count = self_support = baseline_total = 0
    for n in range(bound):
        mixed = bisect_right(shifts,n)
        baseline_total += mixed
        assert runion[n] >= 2*mixed-rintersection[n]
        if rleft[n]+rright[n]:
            self_support += 1
        else:
            assert runion[n] == 2*mixed
        if runion[n] != 2*mixed:
            exceptional_count += 1
            exceptional_mass += runion[n]
    assert baseline_total == mixed_mass
    assert exceptional_count <= self_support <= 2*count**2*3**m
    if m <= 5:
        direct = [0]*bound
        for a in left|right:
            for b in left|right:
                if a+b < bound:
                    direct[a+b] += 1
        assert list(runion) == direct
    return dict(m=m,N=bound,s=count,size=len(left|right),xx=sum(rleft),yy=sum(rright),
                xy=mixed_mass,total=sum(runion),intersection_overcount=overlap,
                exceptional_rows=exceptional_count,exceptional_mass=exceptional_mass,
                overlap_representation_maximum=max(rintersection))


if __name__ == "__main__":
    if sys.flags.optimize:
        raise RuntimeError("run with assertions enabled")
    print(json.dumps([check(m) for m in range(1,10)], indent=2))
