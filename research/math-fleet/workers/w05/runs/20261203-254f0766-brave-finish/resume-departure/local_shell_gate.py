"""Exact sufficient one-color list gate, with an integer physical width."""
from functools import lru_cache
from math import comb


@lru_cache(maxsize=None)
def volume(n, k):
    return sum(comb(n, j) for j in range(min(n, k) + 1)) if k >= 0 else 0


def best_gate(s, h, capacities, top_skips=None, extra_r=None):
    """cap[l] is a protected rank ceiling at l, under the available local reserve.

    Returns (advance, width, top_skips, prefix_len, weight, max_list) in Q units.
    All fake collisions enter the supplied protected ranks. Real fractional steps
    require an independent descent and consume up to (width-1)+(2**h-1) units.
    """
    assert len(capacities) == s + 1
    assert all(a <= b for a, b in zip(capacities, capacities[1:]))
    vs = volume(s, h-1) + volume(s, h-2)
    best = None
    if top_skips is None:
        top_skips = range(s-1)
    for b in top_skips:
        m = s-b
        D = 1 << m
        if best and D >= best[0]:
            continue
        old = volume(m, h)
        if old == D:
            continue
        # All prefixes through L are individually capped. Constant-weight
        # completions need no prefix constraints after L, only one Plotkin bound.
        counts = [1]
        for L in range(b, s):
            if L > b:
                nxt = [0] * (min(L-b, capacities[L])+1)
                for i, v in enumerate(counts):
                    if i < len(nxt): nxt[i] += v
                    if i+1 < len(nxt): nxt[i+1] += v
                counts = nxt
            d = min(h-1, capacities[L+1]) + 1
            if d <= 0:
                continue
            # Bad pairs have one-sided distance >=d. Complementary masks have
            # identical pair distances, so the search can stop at half dimension.
            maxr = m // 2 if extra_r is None else min(m // 2, h+extra_r)
            r0 = max(1, h-1)
            for r in range(r0, maxr+1):
                den = m*d-r*(m-r)
                if den <= 0: break
                M = m*d // den
                F = sum(v*comb(s-L, r-i) for i,v in enumerate(counts)
                        if 0 <= r-i <= s-L)
                if not F:
                    continue
                # (W/D+2) old + M(W+2D)*vs/F >= W if no good list.
                denom = F*(D-old)-M*vs*D
                if denom <= 0:
                    continue
                W = (2*D*F*old + 2*M*vs*D*D)//denom + 1
                advance = W - 1 + max(D-1,(1<<h)-1)
                candidate = (advance,W,b,L,r,M)
                if best is None or candidate < best: best = candidate
    return best


if __name__ == '__main__':
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('s',type=int)
    parser.add_argument('h',type=int)
    parser.add_argument('--slope',default='3/10')
    parser.add_argument('--extra-r',default=12,type=int)
    args = parser.parse_args()
    from fractions import Fraction
    c = Fraction(args.slope)
    cap = [max(2,4 if l>=8 else 0, int(c*l)) for l in range(args.s+1)]
    print(best_gate(args.s,args.h,cap,range(min(25,args.s-1)),args.extra_r))
