"""Exhaustive cross-parameter attachment test on critical labeled Ramsey graphs."""
from collections import Counter
from itertools import combinations
import hashlib
import json
from check_extension_distance import avoiding_labeled_graphs


def run(n, k, l):
    universe = (1 << n) - 1
    stats = Counter()
    gaps = Counter()
    checksum = hashlib.sha256()
    worst = None
    templates = {}
    for q in set((k-2, k-1, l-2, l-1)):
        templates[q] = [(sum(1 << i for i in block), sum(1 << (j*(j-1)//2+i)
            for i, j in combinations(block, 2))) for block in combinations(range(n), q)]

    for edges in avoiding_labeled_graphs(n,k,l):
        graph = sum(1 << (j*(j-1)//2+i) for i, j in edges)
        def cliques(q, red):
            return tuple(s for s, pairs in templates[q]
                         if (graph & pairs == pairs if red else graph & pairs == 0))
        def subsets(mask):
            sub = mask
            while True:
                yield sub
                if not sub:
                    break
                sub = (sub - 1) & mask
        red, blue = cliques(k-1, True), cliques(l-1, False)
        red_lower, blue_lower = cliques(k-2, True), cliques(l-2, False)
        family = [x for x in range(1<<n) if not any(s & x == s for s in red)
                  and not any(t & x == 0 for t in blue)]
        stats['graphs'] += 1
        for a in family:
            other = universe ^ a
            red_in = [s for s in red_lower if s & a == s]
            blue_in = [t for t in blue_lower if t & other == t]
            blue_cross = [t for t in blue if t & a == t]
            red_cross = [s for s in red if s & other == s]
            assert not any(s & a == s for s in red)
            assert not any(t & other == t for t in blue)
            # The count is of extensions of the induced lower-order avoider
            # which remain safe in the opposite color but lose avoidance.
            r_good = set()
            safe_blue = lower_red_good = 0
            for x in subsets(a):
                safe = not any(t & x == 0 for t in blue_cross)
                hit = any(s & x == s for s in red_in)
                safe_blue += safe
                lower_red_good += safe and not hit
                if safe and hit:
                    r_good.add(x)
            b_good = set()
            safe_red = lower_blue_good = 0
            for x in subsets(other):
                safe = not any(s & x == s for s in red_cross)
                hit = any(t & x == 0 for t in blue_in)
                safe_red += safe
                lower_blue_good += safe and not hit
                if safe and hit:
                    b_good.add(x)
            assert len(r_good) == safe_blue - lower_red_good
            assert len(b_good) == safe_red - lower_blue_good
            for x in family:
                assert x & a in r_good and x & other in b_good
            bound = len(r_good) * len(b_good)
            assert len(family) <= bound
            stats['anchors'] += 1
            stats['ordered_pairs'] += len(family)
            stats['exact_product'] += len(family) == bound
            rawr = sum(any(s & x == s for s in red_in) for x in subsets(a))
            rawb = sum(any(t & x == 0 for t in blue_in) for x in subsets(other))
            stats['strict_improvement_over_raw_clique_witness_sets'] += bound < rawr * rawb
            gaps[bound-len(family)] += 1
            key = (bound-len(family),graph,a)
            row = (graph,a,len(family),safe_blue,lower_red_good,safe_red,lower_blue_good,bound)
            if worst is None or key[0] > worst[0][0]:
                worst = (key,row)
            checksum.update((' '.join(map(str,row))+'\n').encode())
    return dict(order=n,k=k,l=l,totals=dict(stats),gap_distribution=dict(sorted(gaps.items())),
                fingerprint_sha256=checksum.hexdigest(),largest_slack_example=worst[1] if worst else None)


if __name__ == '__main__':
    print(json.dumps({'method':'all labeled avoiders by last-vertex insertion; all admissible anchors',
        'field_order':['graph edge mask','anchor mask','feasible stars','blue-safe extensions in A',
        '(k-1,l)-avoiding extensions in A','red-safe extensions outside A',
        '(k,l-1)-avoiding extensions outside A','product bound'],
        'samples':[run(4,3,3),run(7,3,4),run(7,4,3)]},sort_keys=True,indent=2))
