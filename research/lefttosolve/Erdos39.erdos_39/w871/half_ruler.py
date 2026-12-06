"""Integer and primality certificates for one half-residue ruler at scales 67–115."""

from itertools import combinations
from math import comb, isqrt
import json

from review_bands import BANDS, certificate, required_count, seed


def check_prefix():
    width = max(s[-1]-s[0] for s in seed())
    certs = {}
    for first, last, p in BANDS[:3]:
        certificate(p, certs)
        assert p > width
        i = 0
        for j in range(first, last+1):
            k = required_count(j)
            hi = i+k-1
            span = 2*p*(k-1) + pow(hi, 2, p) - pow(i, 2, p)
            assert 0 <= span < 1 << j and hi < p
            width = max(width, span)
            i = hi+1
    assert width == 25488864554212
    return width, certs


def small_rulers():
    rulers = pairs = 0
    for p in range(3, 130, 2):
        if any(p%d == 0 for d in range(2, isqrt(p)+1)):
            continue
        h = (p-1)//2
        colors = [[i for i in range(p) if (i*i%p <= h) == c] for c in (True, False)]
        if p%4 == 1:
            assert tuple(map(len,colors)) == (h+1,h)
        differences = set()
        for color in colors:
            marks = [p*i + i*i%p for i in color]
            for a,b in combinations(marks,2):
                assert b-a >= p-h and b-a not in differences
                differences.add(b-a)
        rulers += 1
        pairs += len(differences)
    return rulers, pairs


def verify(p, last, balanced=True):
    width, certs = check_prefix()
    certificate(p, certs)
    h = (p-1)//2
    assert (not balanced or p%4 == 1) and p-h > width and last >= 92
    k67, k68 = required_count(67), required_count(68)
    assert k67+k68 <= p and (k67-1)**2 <= h and k68**2 <= h
    assert p*(k67-1)+(k67-1)**2 < 1 << 67
    assert p*(k68-1)+1-k68**2 < 1 << 68
    used = k67+k68
    late = []
    margins = []
    for j in range(69, last+1):
        k, length = required_count(j), 1 << j
        window = (length-1-h)//p+1
        assert 1 <= window and p*(window-1)+h < length
        windows = (p+window-1)//window
        if windows == 1 and balanced:
            late.append((j,k))
        else:
            assert not late
            margin = p-used-2*windows*(k-1)
            assert margin > 0
            margins.append((j,margin))
            used += k
    if not balanced:
        return {"prime": p, "last": last, "minimum_margin": min(margins,key=lambda t:t[1]),
                "total_indices": used, "fits": True}
    # Both residual bins have this capacity, regardless of every earlier choice.
    capacity = h-used
    load = [0,0]
    allocation = [[],[]]
    for j,k in reversed(late):
        b = min(range(2),key=load.__getitem__)
        allocation[b].append(j)
        load[b] += k
    fits = max(load) <= capacity
    return dict(prime=p, last=last, first_whole_window=late[0][0], used_before_bins=used,
                guaranteed_capacity_per_bin=capacity, bin_loads=load, allocation=allocation,
                narrowest_window_margin=min(margins,key=lambda t:t[1]), fits=fits,
                source_count=sum(required_count(j) for j in range(last+1)),
                last_block=required_count(last), prime_lucas_certificate=certs[p],
                prime_certificate_nodes=len(certs))


def ceiling_at_116():
    k = required_count(67)
    max_prime = ((1 << 68)-2)//(2*k-3)
    total = sum(required_count(j) for j in range(67,117))
    minimum_indices = total-comb(50,2)
    assert max_prime < minimum_indices
    return max_prime, minimum_indices


if __name__ == "__main__":
    print("original uniform-window bound:", verify(52000000000079,114,False))
    result = verify(56000000000053,115)
    assert result["fits"] and result["last_block"] == 14888571372696
    assert result["source_count"] == 53105028821841
    assert not verify(56000000000053,116)["fits"]
    print(json.dumps(result,indent=2))
    print("maximum common prime, minimum indices for 116:", *ceiling_at_116())
    print("small primes, checked within-block positive differences:", *small_rulers())
