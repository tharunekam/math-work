"""Exact top-block certificates for 40 <= n <= 228.

Fix k=n-s, hence the singleton subset size b=2k-2.  Hypergeometric
top S counts increase in likelihood-ratio order with n, and top R counts
decrease.  A reference using S at n_lo and R at n_hi therefore works for
all n in that interval, provided the S upper support is already full.
Smaller n are checked singly. Every arithmetic operation is integral.
"""
from functools import lru_cache
from math import comb
from pathlib import Path
import hashlib
import json
import sys
import time


@lru_cache(None)
def choose(n, k):
    return comb(n, k) if 0 <= k <= n else 0


def min_upper(rows):
    """Minimum mass of an upper set, including the empty set."""
    prev = [0] * (len(rows[0]) + 1)
    for row in rows:
        suffix = 0
        best = prev[-1]
        cur = [best]
        for j in range(len(row)-1, -1, -1):
            suffix += row[j]
            best = min(best, prev[j])
            cur.append(best + suffix)
        prev = cur[::-1]
    return min(prev)


def densities(g):
    direct = []
    for d in range(2, 3*g+1):
        pscale = (g-1)**d*g*g
        gscale = g**d
        rows = []
        for u in range(g+1):
            row = []
            for v in range(g+1):
                L = 2*u+v
                value = pscale*choose(L,d) - gscale*(
                    (g-u)*(g-v)*choose(L,d)
                    + u*(g-v)*choose(L-2,d)
                    + (g-u)*v*choose(L-1,d)
                    + u*v*choose(L-3,d))
                row.append(value)
            rows.append(row)
        if any(x < 0 for row in rows for x in row):
            direct.append((d, rows))
    hinges = [[], []]
    for u in range(g+1):
        pair = [[], []]
        for v in range(g+1):
            L = 2*u+v
            pa = (g-1)**L*g**(3*g+2-L)
            pb = L*(g-1)**(L-1)*g**(3*g+2-L) if L else 0
            pair[0].append(pa-(g-u)*(g-v)*g**(3*g))
            pair[1].append(2*pa+pb-(g-u)*(2*g-v)*g**(3*g))
        for j in (0, 1):
            hinges[j].append(pair[j])
    return direct, hinges


def check_box(g, k, lo, hi, direct, hinges):
    # All upper U endpoints must be present unless this is one exact n.
    assert lo == hi or lo-k >= g
    b = 2*k-2
    us = range(max(0,g-k), min(g,lo-k)+1)
    vs = range(max(0,b-hi+g), min(g,b)+1)
    wu = [choose(g,u)*choose(lo-g,lo-k-u) for u in us]
    wv = [choose(g,v)*choose(hi-g,b-v) for v in vs]
    assert all(w > 0 for w in wu+wv)
    def value(grid):
        return min_upper([[grid[u][v]*wu[i]*wv[j]
                           for j,v in enumerate(vs)]
                          for i,u in enumerate(us)])
    if all(value(h) == 0 for h in hinges):
        return "two_hinges"
    for d, grid in direct:
        if d > 2*us[-1]+vs[-1]:
            break
        if value(grid) < 0:
            return None
    return "all_gap_degrees"


def certify(g, k, lo, hi, direct, hinges, output, counts):
    counts['boxes_tested'] += 1
    method = check_box(g,k,lo,hi,direct,hinges)
    if method is not None:
        row = dict(g=g,k=k,n_lo=lo,n_hi=hi,s="n-k",b=2*k-2,
                   method=method,minimum_upper_set_mass=0)
        output.write(json.dumps(row,separators=(',',':'))+'\n')
        counts['accepted_boxes'] += 1
        counts['covered_triples'] += hi-lo+1
        counts[method] = counts.get(method,0)+1
        return
    if lo == hi:
        raise AssertionError(('FAILED',g,k,lo))
    mid = (lo+hi)//2
    certify(g,k,lo,mid,direct,hinges,output,counts)
    certify(g,k,mid+1,hi,direct,hinges,output,counts)


def main():
    root = Path(__file__).resolve().parent
    g0, g1 = map(int,sys.argv[1:3]) if len(sys.argv)>1 else (2,39)
    target = root/f'boxes-g{g0}-{g1}.jsonl'
    counts = dict(boxes_tested=0,accepted_boxes=0,covered_triples=0)
    start = time.monotonic()
    expected = 0
    with target.open('w') as out:
        for g in range(g0,g1+1):
            direct, hinges = densities(g)
            before = counts.copy()
            for k in range(1,115):
                lo = max(40,2*k-1)
                hi = min(228,(34*k+2)//3)
                if lo > hi:
                    continue
                expected += hi-lo+1
                cut = min(hi+1,g+k)
                for n in range(lo,cut):
                    certify(g,k,n,n,direct,hinges,out,counts)
                lo = max(lo,cut)
                if lo <= hi:
                    certify(g,k,lo,hi,direct,hinges,out,counts)
            out.flush()
            print(json.dumps(dict(g=g,seconds=round(time.monotonic()-start,2),
                  accepted=counts['accepted_boxes']-before['accepted_boxes'],
                  triples=counts['covered_triples']-before['covered_triples'])),flush=True)
    assert counts['covered_triples'] == expected
    receipt = dict(**counts,expected_triples=expected,g_range=[g0,g1],n_range=[40,228],
                   seconds=round(time.monotonic()-start,3),
                   source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                   certificate_sha256=hashlib.sha256(target.read_bytes()).hexdigest(),
                   status='passed',scope='q0 middle-density top-block comparison')
    (root/f'receipt-g{g0}-{g1}.json').write_text(json.dumps(receipt,indent=2)+'\n')
    print(json.dumps(receipt),flush=True)


if __name__ == '__main__':
    main()
