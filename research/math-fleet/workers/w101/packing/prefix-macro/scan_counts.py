"""Necessary scanline cardinalities in a square tiled by distinct oblong labels.

Let K be the set of achievable counts of distinct labels whose selected
spans (k or k+1 for each selected k) add to the board side S. If K={r},
every horizontal and vertical scan of the tiling crosses exactly r tiles.
Summing tile incidences in both directions gives sum(2k+1)=2rS.

Place one directed edge from the bottom coordinate to the top coordinate
of each tile. At every internal height the number of tiles ending equals
the number starting: the scan counts immediately below and above both
equal r. The bottom and top boundaries have r outgoing and r incoming
edges. The graph has no cycles (each tile has positive height), so
repeatedly following and removing a bottom-to-top path partitions its
edges into r paths. Each such path uses distinct tiles whose heights sum
to S, so by hypothesis it has r edges. The tile count n is therefore r².

Put u_i=2k_i+1. The area identity gives sum(u_i²)=4S²+n. Thus
n*sum(u_i²)-sum(u_i)²=n². The same quantity is the sum of (u_i-u_j)²
over unordered pairs. All u_i are distinct odd integers, so each term
is at least 4, and n² >= 2n(n-1) forces n<=2. The only positive square
cardinality then is 1, whose lone oblong cannot tile the square.

For general K, the strip sum is the sum of 2S members of K. Consequently
its range and its residue modulo the gcd of pairwise differences are
necessary even when multiple scan counts are possible.
"""
from collections import Counter
from math import gcd, isqrt
from survey import full_lines_fit, inventories, partition_tiles, prefix_area

def line_counts(side, labels):
    if not labels:
        return ()
    n = min(len(labels), side // min(labels))
    sums = [1] + [0] * n
    for seen,k in enumerate(labels,1):
        for t in range(min(seen,n),0,-1):
            sums[t] |= sums[t-1] << k
    # Each of the t selected labels may independently contribute k or k+1.
    return tuple(t for t in range(1,n+1)
                 if (sums[t] >> (side-t)) & ((1 << (t+1))-1))

def necessary(side,labels):
    counts = line_counts(side,labels)
    if len(counts) < 2:
        return "fewer_than_two_counts"
    perimeter = sum(2*k+1 for k in labels)
    target = perimeter-2*side*counts[0]
    if not 0 <= target <= 2*side*(counts[-1]-counts[0]):
        return "strip_total_out_of_range"
    step = 0
    for t in counts:
        step = gcd(step,t-counts[0])
    if target % step:
        return "strip_total_wrong_residue"
    return "passes"

def survey(a,b,only_min=False):
    totals=Counter()
    unresolved=[]
    for side in range(2,isqrt(prefix_area(b)-prefix_area(a-1))+1,2):
        for mask in inventories(a-1,b,side*side):
            if only_min and not mask&1: continue
            totals["square_area"]+=1
            tiles,_=partition_tiles(b,a-1,mask)
            if not full_lines_fit(tiles,side): continue
            totals["full_lines_fit"]+=1
            status=necessary(side,[k for _,_,k in tiles])
            totals[status]+=1
            if status=="passes": unresolved.append((side,mask))
    return dict(totals),unresolved

if __name__ == "__main__":
    import argparse
    import json
    p = argparse.ArgumentParser(description="Classify square-area inventories by scan counts.")
    p.add_argument("first", type=int)
    p.add_argument("last", type=int)
    p.add_argument("--require-first", action="store_true")
    args = p.parse_args()
    if not 1<=args.first<=args.last:
        p.error("Expected 1 <= first <= last")
    counts,_ = survey(args.first,args.last,args.require_first)
    print(json.dumps(counts,sort_keys=True))
