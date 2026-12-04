#!/usr/bin/env python3
"""Check every window for four finite large-divisor packing countermodels.

For a fixed divisor d, membership in the maximal permitted pack is equivalent
to r=n%d>0 and r<=K<=min(d-1,n-d*d-1). Interval endpoint events therefore count
every possible pack exactly. No d>isqrt(n-1) can occur, and K at or above that
square-root bound has no members. The smallest case also receives an independent
direct count of every possible (K,d), without using the event algorithm.
"""
from datetime import datetime, timezone
from hashlib import sha256
import json
from math import isqrt
from pathlib import Path


ENDPOINTS = (3243240, 52252200, 1026665640, 1420539120)


def sweep(n):
    bound = isqrt(n-1)
    events = [0]*(bound+2)
    for d in range(1,bound+1):
        residue = n % d
        last = min(d-1,n-d*d-1)
        if 0 < residue <= last:
            events[residue] += 1
            events[last+1] -= 1
    count = 0
    rows = []
    for K in range(1,bound+1):
        count += events[K]
        rows.append((K,count,4*count-K*(K+5)))
    assert rows[-1][1] == 0
    return rows


def main():
    results = []
    for n in ENDPOINTS:
        rows = sweep(n)
        direct_checked = n == min(ENDPOINTS)
        if direct_checked:
            for K,count,_ in rows:
                direct = sum(0 < n % d <= K
                             for d in range(K+1,isqrt(n-K-1)+1))
                assert direct == count, (n,K,count,direct)
        positive = [K for K,count,margin in rows if margin > 0]
        assert not positive
        best = max(rows,key=lambda row:row[2])
        result = {"n":n,"checked_all_K_from":1,"checked_all_K_through":rows[-1][0],
                  "tail":"For every larger K the admissible divisor set is empty.",
                  "positive_excess_windows":positive,
                  "largest_margin":{"K":best[0],"D_count":best[1],"margin":best[2]},
                  "independent_direct_all_pairs_crosscheck":direct_checked,
                  "all_rows_sha256":sha256(json.dumps(rows,separators=(',',':')).encode()).hexdigest()}
        results.append(result)
        print(json.dumps(result),flush=True)
    output = Path(__file__).with_name('large_pack_sweep.json')
    output.write_text(json.dumps({"created_at":datetime.now(timezone.utc).isoformat(),
        "scope":"Complete finite countermodels to the large-divisor-only sufficient criterion, not to the mass criterion and not to the full root conjecture.",
        "script_sha256":sha256(Path(__file__).read_bytes()).hexdigest(),
        "results":results},indent=2)+'\n')


if __name__ == '__main__':
    main()
