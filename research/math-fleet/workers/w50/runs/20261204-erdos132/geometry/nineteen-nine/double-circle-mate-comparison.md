# Adjacent diameter mates and penultimate observers

Let A,B be sites at distance s, 0<s≤L. Suppose u is at distance L from both and V is at distance D>L from both, with |V−u|≤L. Set r=D/L and let X=B+r(u−B). Then

    |V−X| ≤ (r−1)s/√3.

Take B=(0,0), A=(s,0). Both centers have horizontal coordinate s/2. The two center heights have the same sign: opposite signs would give distance at least sqrt(D²−s²/4)+sqrt(L²−s²/4)>L. Reflect to make both positive. Put h=sqrt(L²−s²/4) and k=sqrt(D²−s²/4). The horizontal discrepancy between V and X has size E=(r−1)s/2. Their vertical discrepancy k−rh is nonnegative and equals

    (r²−1)s² / (4(k+rh)).

Since k≥√3 D/2 and rh≥√3 D/2, dividing by E bounds the vertical discrepancy by E/√3: indeed (r+1)s≤2D. The Euclidean distance is at most 2E/√3, proving the assertion. The estimate is independent of how the sites sit in a polygon.

Suppose now that A,B,C have one common L-observer u, and that the pairs AB and BC have respective common D-mates V,W. Assume |AB|,|BC|≤L and |V−u|,|W−u|≤L. Using the same homothetic point X about B twice gives

    |V−W| ≤ (r−1)(|AB|+|BC|)/√3.

If the two L-observers are u and v instead, the reverse triangle inequality gives

    abs(|V−W|−r|u−v|) ≤ (r−1)(|AB|+|BC|)/√3.

In a bare odd diameter cycle, each pair of consecutive boundary sites has one common diameter mate, so these inequalities apply at every pair of consecutive boundary edges with suitable outsider spokes. In either an eleven-cycle or a nine-cycle, three induced diameter edges force D/L≤2/√3 by the diameter direction packing bound. For a single outsider seeing three consecutive sites, the opposite mate-to-mate distance is then at most (2/3−1/√3)(|AB|+|BC|), strictly less than 9/100 of that sum. This provides an ordinary linear inequality in the actual distance palette even when the squared ranks do not fix coordinates. It also applies on the nine-cycle of primary orbit 198 at order nineteen. All distances from an outsider to an old diameter endpoint are ≤L by definition.
