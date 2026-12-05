"""Check the single-even-vertex residual against finite graph data."""

from hashlib import sha256
import json
from check_asymmetric import record


def census():
    counts = dict(graphs=0, positive_correction=0, tight_cost_bound=0, positive_and_tight=0)
    witnesses = {}
    fingerprint = sha256()
    for n in (3, 5):
        for mask in range(1 << (n * (n - 1) // 2)):
            sample = record(n, mask)
            a, b = sample["red_cap"], sample["blue_cap"]
            lo, hi = sample["red_degree_interval"]
            cost = lambda d: (3 * (2*d - (n - 1)) - (a-b)) ** 2
            degrees = [(x+n-1)//2 for x in sample["signed_degrees"]]
            assert any(d % 2 == 0 for d in degrees)
            m = min(cost(d) for d in range(lo,hi+1))
            u = min(cost(d) for d in range(lo,hi+1) if d % 2 == 0)
            lower = n*m+(u-m)
            assert lower <= sample["square_residual"]
            assert 3*n*(n-1)*(n-1-2*(a+b))+lower <= n*(a-b)**2
            positive = u > m
            tight = lower == sample["square_residual"]
            counts["graphs"] += 1
            counts["positive_correction"] += int(positive)
            counts["tight_cost_bound"] += int(tight)
            counts["positive_and_tight"] += int(positive and tight)
            detail = dict(graph=sample["graph"], admissible_red_degrees=[lo,hi], degrees=degrees,
                          min_square=m, even_min_square=u, guaranteed_residual=lower,
                          actual_residual=sample["square_residual"])
            if positive:
                witnesses.setdefault("positive",detail)
            if positive and tight:
                witnesses.setdefault("positive_and_tight",detail)
            fingerprint.update((json.dumps(detail,sort_keys=True,separators=(",",":"))+"\n").encode())
    n,p,q,a,b=71,26,48,7,30
    domain=range(max(0,n-q),min(n-1,p-1)+1)
    vertex_scores={str(d):(3*(2*d-(n-1))-(a-b))**2 for d in domain}
    t2=min(vertex_scores.values());u2=min(vertex_scores[str(d)] for d in domain if d%2==0)
    base=3*n*(n-1)*(n-1-2*(a+b))
    left=base+n*t2;right=n*(a-b)**2
    assert (left,right,left+(u2-t2))==(37559,37559,38039)
    return dict(
        graph_domain="All labeled graphs of odd orders 3 and 5, masks and colors as in check_asymmetric.py.",
        counts=counts,records_sha256=fingerprint.hexdigest(),exact_witnesses=witnesses,
        four_seven=dict(n=n,first_level=[p,q],second_level=[a,b],scores_by_red_degree=vertex_scores,
                        minimum=t2,even_minimum=u2,square_only_left=left,right=right,
                        even_corrected_left=left+u2-t2),
        nine_odd_degree_only=dict(n=9,first_level=[4,6],admissible_red_blue_degree_pairs=[[3,5]],
                                  contradiction="A graph of odd order has an even-degree vertex."),
    )


if __name__ == "__main__":
    print(json.dumps(census(),sort_keys=True,indent=2))
