"""Screen finite h,s, given previously counted bad differences and lower rooms."""

import json
from fractions import Fraction
from math import comb, isqrt
from pathlib import Path
from functools import cache
from finite_bins import histogram, dual_bound


@cache
def read_bad(h):
    f = Path(__file__).with_name(f'exact-bad-budget-{h-1}.json')
    return {d['width']: int(d['bad']) for d in json.loads(f.read_bytes())['rows']}


def best(h, s):
    # Relaxes room and geometry only via true bounds that can be charged later.
    # Reserve for the smaller-height corridor itself must still be added.
    m = h - 1
    numerator = None
    choice = None
    count = read_bad(h)
    for l in range(1, min(s - 2*h, max(count)) + 1):
        bad = count[l]
        for w in range(1, s):
            if numerator is not None and (1 << w) >= numerator:
                break
            hist = histogram(s, m, l, w)
            linear = sum(x*y for x,y in hist.items())
            if linear >= 1 << w: continue
            square = sum(x*x*y for x,y in hist.items())
            if linear + isqrt(4*bad*square) >= 1 << w and dual_bound(hist, bad) >= 1 << w: continue
            # W sites, aligned witness, plus space for a possibly new mask.
            # The mask room can also be charged once using a stagewise maximum.
            num = (1 << w) + (1 << (l+1)) + (1 << h)
            if numerator is None or num < numerator:
                numerator, choice = num, (l, w, bad)
    if numerator is None:
        return None
    return float(Fraction(numerator, 1 << s)), *choice


if __name__ == '__main__':
    import argparse
    pars = argparse.ArgumentParser()
    pars.add_argument('--height', type=int, required=True)
    args = pars.parse_args()
    h = args.height
    total = 0.
    for s in range((64*h + 6)//7 - 1, 3*h, -1):
        row = best(h, s)
        if not row:
            idx = s; print('first missing', idx);break
        total += row[0]
        print(s,row,'running',round(total,7),flush=True)
