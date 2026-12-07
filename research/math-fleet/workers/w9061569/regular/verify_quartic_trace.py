"""An infinite family of prescribed quartic leaves passing rational trace.

Use the fixed X,Y in verify_quartic_switch.py. For even s >= 4 with
3 not dividing s, put k=s^2, N=k(k-1)+5 and m=N-24-30s. The leave is

    X + Y + (6s copies of K5) + Circ(m; +/-1,+/-2),

where + denotes disjoint union. Here m >= 101 is odd and 2 mod 3.
The proof in verify_quartic_switch.py shows that the rational
characteristic polynomial of L on the sum-zero subspace H is a square.
The additional clique summands occur in identical pairs.

Let c=k-1. Since L is real symmetric it is semisimple over Q. For each
irreducible rational spectral factor f other than x+1, write its space
as an even number of copies of K=Q[x]/f, with L acting by alpha=[x].
On each pair of copies the map (u,v) -> ((c-alpha)v,u) squares to c-L
and has rational trace zero. On the rational (-1)-eigenspace the desired
square is kI=s^2 I. Its dimension D is even and D >= 24s from the
cliques alone. Take (D-s)/2 signs +s and (D+s)/2 signs -s to supply trace
-s^2=-k. Extending by +k on the constant line gives a rational matrix
R with row sum k, trace zero and R^2=(k-1)I+J-L. On the constant line
this last equality follows from k-1+N-4=k^2. The construction asserts
only rational square-root and trace feasibility.

Over F3, k is 1 mod 3 and N is 2 mod 3. The X,Y contributions to the
1-eigenspace have odd sum. The paired cliques contribute even dimension.
The circulant contributes odd dimension because inverse nontrivial
frequencies pair and the simple constant frequency contributes one.
Removing the global constant dimension leaves odd dimension on H.
Any adjacency square root there must square to (k-2)I=2I over F3,
which requires even dimension. These prescribed leaves are therefore
excluded for infinitely many k despite rational square-root and trace
feasibility. This does not quantify over other quartic leaves.

Run in the same directory as verify_quartic_switch.py.
"""
import json
from verify_quartic_switch import components, circulant, direct_sum, nullity_at_one


def verify(s=4):
    assert s >= 4 and s % 2 == 0 and s % 3
    k = s*s
    n = k*(k-1)+5
    m = n-24-30*s
    clique_count = 6*s
    assert m >= 101 and m % 2 and m % 3 == 2
    x,y = components()
    clique = [[int(i != j) for j in range(5)] for i in range(5)]
    blocks = [x,y] + [clique]*clique_count + [circulant(m)]
    leave = direct_sum(blocks)
    assert len(leave) == n and all(sum(row) == 4 for row in leave)
    h = [[leave[i][j]-leave[i][-1] for j in range(n-1)] for i in range(n-1)]
    hnull = nullity_at_one(h)
    xdim, ydim = nullity_at_one(x), nullity_at_one(y)
    fdim = nullity_at_one(blocks[-1])
    assert hnull == xdim+ydim+clique_count*nullity_at_one(clique)+fdim-1
    assert hnull % 2 and (k-2) % 3 == 2
    capacity = 4*clique_count
    positives = (capacity-s)//2
    negatives = (capacity+s)//2
    assert positives >= 0 and positives+negatives == capacity
    assert s*(positives-negatives) == -k
    return {"s": s, "degree": k, "order": n, "clique_count": clique_count,
            "circulant_order": m, "zero_sum_mod3_nullity": hnull,
            "circulant_mod3_nullity": fdim, "clique_trace_capacity": capacity,
            "positive_clique_signs": positives, "negative_clique_signs": negatives,
            "zero_sum_rational_trace": -k, "rational_full_trace": 0}


if __name__ == "__main__":
    print(json.dumps(verify(),indent=2))
