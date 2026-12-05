"""Count the no-wrap translations in the endpoint-loss proof exactly."""

import json
from collections import defaultdict
from fractions import Fraction
from itertools import combinations

from verify import primitive_polynomial


def trace_line(q):
    period = q*q-1
    poly = primitive_polynomial(2*(q.bit_length()-1))
    powers = []
    x = 1
    for _ in range(period):
        powers.append(x)
        x <<= 1
        if x > period:
            x ^= poly
    assert x == 1 and len(set(powers)) == period
    return [i for i in range(period) if powers[i] ^ powers[i*q % period] == 1]


def nowrap_count(period, r, ends):
    pieces = []
    for y in ends:
        start = (period-r-y) % period
        stop = start+r
        pieces.append((start,min(stop,period)))
        if stop > period:
            pieces.append((0,stop-period))
    covered = 0
    end = 0
    for left, right in sorted(pieces):
        covered += max(0,right-max(left,end))
        end = max(end,right)
    assert covered <= 8*r
    return period-covered


def verify(q):
    period = q*q-1
    D = trace_line(q)
    E = [5*x % period for x in D]
    cross = defaultdict(list)
    for x in D:
        for y in E:
            cross[(x-y)%period].append((x,y))
    within = [{(x-y)%period:y for x in S for y in S if x!=y} for S in [D,E]]
    inv = pow(2,-1,period)
    U = sorted(inv*t%period for t,pairs in cross.items() if len(pairs)==3)
    assert len(U) == (q-2)**2//6
    bins = [[] for _ in range(16)]
    for point in U:
        bins[16*point//period].append(point)
    pairs = 0
    charged = 0
    for group in bins:
        for u,v in combinations(group,2):
            r = v-u
            if r%(q+1)==0:
                continue
            a = (u+v)%period
            ends = [within[0][r], (a+within[1][r])%period]
            ends.extend((a+y)%period for _,y in cross[(a+r)%period])
            ends.extend(x for x,_ in cross[(a-r)%period])
            assert len(ends)==8
            count = nowrap_count(period,r,ends)
            if q <= 32:
                direct = sum(all((y+b)%period+r < period for y in ends) for b in range(period))
                assert direct==count
            charged += count
            pairs += 1
    return {"q":q,"period":period,"rich_translates":len(U),"eligible_bin_pairs":pairs,
            "charged_phase_residue_triples":charged,"mean_charged_residues":str(Fraction(charged,period**2)),
            "mean_missing_label_lower_bound":str(Fraction(charged,period**2*(2*q-1)))}


if __name__ == "__main__":
    print(json.dumps([verify(q) for q in [8,32,128]],indent=2))
