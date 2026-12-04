# Exposed-edge interpolation by the binary price recurrence

At a reduced price a/d in (0,1), assign an integer cost aP+(d-a)N and
slope P-N to every canonical signed payment of a binary word. Use U,V for
the candidates for consecutive numbers x,x+1, initialized at width zero
by the singleton pairs (0,0),(1,0) of sign counts. An appended bit
produces U,M or M,V, with M the union of U shifted by one positive term
and V shifted by one negative term.

For each endpoint track its minimum cost and the minimum and maximum
slope among minimizers. All minimizing slopes are congruent modulo d:
cost=dN+a(P-N), and a and d are coprime. The invariant asserts that
every member of that residue class between the two endpoints is attained.
In addition both differences of adjacent low slopes and adjacent high
slopes, subtracting U's slope from V's, are at most one.

Write g=cost(V)-cost(U) and Z=high(V)-low(U). The price gap is in
[a-d,a]. Maintain an integer k with 0≤k<d and

    g ≡ (1-k)a modulo d,        Z≥1-k.

The base has g=a, Z=1 and k=0. When the middle picks U shifted by one
positive, the even child resets the gap to a with Z≥1. The odd child
changes g to g-a and decreases Z by one. When the middle picks V
shifted by one negative, the odd child resets the gap to a-d with Z≥1.
The even child changes g to g+d-a and decreases Z by one. A reset can
therefore use k=0. Either strict continuation can use k+1: k=d-1
would imply g≡2a modulo d, and the unique such value in [a-d,a] is
2a-d, the tie. The slope-difference invariants follow directly under
these same four updates.

At a tie the middle low slope is low(V)-1 and its high slope is
high(U)+1, by the two adjacent-slope inequalities. The translated
attainable progressions overlap or touch at distance d because
Z≥2-d. Their union is the full progression from the new low to the
new high. Both children now have reset price gaps and Z≥1, completing
the induction.

If a minimizing edge at integer cost dm straddles slope zero then
zero is in its residue class, again by coprimality. Consequently
(m,m) is an actual canonical payment. This avoids the neutral-block
order argument in the equality case.

The strict inequality uses the original sharp splice. A convenient
finite closure fact is that any payment in U can move to a payment
in V with at most one additional positive term and no additional
negatives; the converse allows one additional negative term. Induction
on the displayed union verifies both statements. Thus, at a splice
whose two carries differ, the opposite-carry high suffix admits a
canonical replacement dominated by the corrected counts. Concatenating
it with the low prefix establishes the strict rounding theorem
directly for the finite canonical input language.
