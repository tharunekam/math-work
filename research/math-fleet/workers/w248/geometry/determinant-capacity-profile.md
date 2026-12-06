# Determinant capacities strengthen the two-column sphere comparison at every radius

Let X be a complete ball or upper tail of the original signed word metric on SL₂(ℤ/n). Denote by Y the exterior of its full closed bilateral marked neighborhood. If X=B_r then Y is the sphere r+1; if X=U_r then Y is the sphere r−1 (for r>0). This comparison improves lower bounds on |Y| from the distributions of the two primitive columns, without needing the adjacent sphere's population.

Write h(v),j(v) for the two column counts of X. They provide lower bounds e(v),f(v) for the first and second column counts of Y. For the first column use the right-translation cycle, the four left marks, and the incoming second columns under right rotation, as in two-column-profile.md. For the second column take the maximum of j(w), the four incoming left-mark j counts, and h(w),h(−w) from right rotations; subtract j(w). The involution H(g)=Dg⁻¹D with D=diag(1,−1) preserves the metric and both X and Y. In matrix coordinates it interchanges a and d while retaining b and c. Thus e bounds the counts of (a,c) and (d,c), and f bounds the counts of (b,d) and (b,a).

## A sharp rectangle lower bound

For a finite table of nonnegative integer cell counts bounded by q, suppose its row and column sums are bounded below by vectors E,F. For any i rows and j columns, summing their demands double-counts their rectangle by at most qij. Hence the entire table contains at least

    C_q(E,F)=max_(i,j) [sum of i largest E + sum of j largest F − qij].

Both indices include zero. This bound is sharp given just these two lower-demand vectors and a complete rectangle of permitted entries when the demands are feasible. One proof represents the selected cells as integral edges of capacity q between the row and column vertices. A maximum flow with left capacities E and right capacities F meets as many units of the two demands jointly as possible. Its minimum cut gives total demands minus this common flow exactly as the displayed maximum. Any unmet left and right demands can be completed by extra edges since their complete individual degrees suffice; no unused edge directly joins two vertices with residual demands after a maximum flow.

Apply the bound both to Y and X∪Y on the same arithmetic block. If the exact marginals of X there are H,J with common total u, its independent lower bound is

    max(C_q(E,F), C_q(E+H,F+J)−u).

Sum over the partition of the group, then take the best of the following three partitions. With c fixed, let g=gcd(c,n), gcd(0,n)=n. If a is fixed modulo g then d must belong to the reciprocal residue class modulo g; all such pairs have exactly g completions b, so q=g. Both sides use the first-column demands e. With b fixed the same determinant calculation connects a,d and q=gcd(b,n); both sides use the second-column demands f. Finally with a fixed, g=gcd(a,n) and bc≡−1 mod g, the first coordinate c and second coordinate b lie in negative reciprocal residue classes; the missing d has g choices. This cross-partition uses e and f. These are complete capacity tables on each permissible pair of residues, including composite n. Distinct blocks in one partition count disjoint physical matrices.

## Even target parity

For even n split the source by the sign p of its reduction in SL₂(F₂), and use the open-neighborhood demands targeting q′=1−p. For the first column the closed-in-source two-sided translation lower bound becomes min(n/2,t+1) for t>0 and zero otherwise. Use only the four left marks and the incoming other columns for the remaining terms, then subtract occupancy of the opposing parity and take positive part. The same construction without a translation-cycle term applies to the second column. When X is a ball or tail take p=r mod 2; all its exterior belongs to q′. In the tables for X∪Y use only X of the target parity.

For a fixed coordinate with g as above, all lifts in a cell vary by n/g in the missing coordinate. If n/g is odd, the target parity has exactly g/2 lifts, still on the original modulus-g block. If n/g is even, every cell has one parity and one further residue bit splits each modulus-g row and column into complete modulus-2g blocks of capacity g. For fixed c or b odd, the sign is 1+a+d mod 2; for fixed c or b even the opposite coordinate b or c supplies the sign, so ad≡1+q′g mod 2g. For fixed a odd the sign is b+c mod 2. For fixed a even the sign is 1+d, so bc≡(1+q′)g−1 mod 2g. The determinant conditions give a unique paired residue for each row residue. These formulas follow from the six marked matrices modulo two.

The supplied verifier reproduces all 97 original signed BFS histograms at n=3,…,99, checking that every bound lies between its established marginal predecessor and the true adjacent sphere. It strengthens 810 uncolored prefix estimates and 723 uncolored tail estimates, plus 487 and 462 parity-restricted estimates. The number of certified adjacent comparisons rises from 1,390 to 1,393 before the first mode and from 506 to 509 after it. The six new certificates, including the previously missed 25→24 comparison at n=90, are reported with the old bound, improved bound, and exact source sphere in determinant-capacity-results.json. The general inequalities apply to every modulus; these six extra cases report the change on this finite reference family.
