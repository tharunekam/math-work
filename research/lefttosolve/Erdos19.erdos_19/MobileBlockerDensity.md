# A density condition for a uniform counterexample

Take an inclusion-minimal counterexample among rank-r linear families on n
points. Assume r≥3 and n≥2r²−r. Delete a line x and properly color what
remains with n colors. Let m count the lines including x,
t count the other lines meeting x, and b count the colors containing just
one such line. Write d=⌊(n−1)/(r−1)⌋ and M=d+(r−1)².

Every color meets x, so t≥n and b≥2n−t. The pencil estimate gives
t≤r⌊(n−r)/(r−1)⌋. Denote the b unique blockers by Y.

* Each y in Y meets a member of every color. Otherwise replace y with x
  in its color and put y in the color that misses it. These replacements
  give a proper coloring of the entire family. The color of y itself meets
  y because y has positive rank.
* Therefore y meets at least n distinct colored lines. At most M−1 of them
  also meet x. The common closed neighborhood of x and y has at most M
  members and includes the uncolored x.
* Each colored line A disjoint from x meets at most r² members of Y.
  Any such member meets both A and x, so it is determined by a pair in
  A×x. Distinct pairs need not all be realized.

Count the incident pairs (y,A) with y in Y and A disjoint from x. There
are m−1−t choices of A. The resulting necessary inequality is

    r² (m−1−t) ≥ b (n−M+1).

In particular, a uniform family in the high-rank range is n-colorable if

    r² max(0,m−1−n) < max(0,2n−r⌊(n−r)/(r−1)⌋) max(0,n+1−M).

Indeed the same strict upper bound holds for all smaller subfamilies. Apply
it to a minimal counterexample and use t≥n in the first factor and the
pencil upper bound for t in the lower bound for b. This sufficient
condition does not require that the deletion classes have size at least two.

For fixed r the leading coefficient of the lower bound on m is
(r−2)²/[r²(r−1)²] times n². For example, r=4,n=1000 gives d=333, M=342,
t≤1328, and b≥672. The displayed sufficient condition covers m≤28678.
Keeping t in both sides of the sharper inequality forces m≥29007:
for this example the lower bound 1+t+⌈(2000−t)659/16⌉ is minimized at
t=1328. `uniform_density_by_blocker_count`, `uniform_density_range`,
`density_configuration_chromaticNumber`, and `rank_four_order_thousand`
are kernel-checked. Their formal statements require only r≥2 plus the
displayed strict density condition, with positive n for the parameterized
test. [Checker receipt](receipts/47471134727/receipt.json)
