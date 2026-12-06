# Full signed triple coverage with a prescribed diagonal set

Write U(A)={a+b−c:a,b,c∈A} and J(A)={2a−c:a,c∈A}. Let F be any finite ordinary B₃ set of nonnegative integers, let S be any subset of the integers, and let f(H)→∞. One can extend F to an infinite ordinary B₃ row A⊆ℕ satisfying

$$
U(A)=\mathbb Z,\qquad |(J(A)\triangle S)\cap[-H,H]|\le f(H)
$$

for all sufficiently large H. Its vertex count and its count of positive differences through H may simultaneously be bounded by f(H). Thus the distinction between equal-positive and unequal-positive signed representations can code any specified set up to a discrepancy of arbitrarily slow growth, on a single row that covers every signed target.

In the opposite direction every ordinary B₃ row obeys the exact finite necessary condition
$$
|([-H,2H]\cap\mathbb Z)\setminus J(A)|
\ \ge\ a(H){a(H)-1\choose2},\quad a(H)=|A\cap[0,H]|.
$$
In particular if J(A) has two-sided natural density one then a(H)=o(H^(1/3)), stronger than the Erdős 41 lower-limit conclusion for this subclass. No density assertion about J(A) for an arbitrary infinite row is assumed.

## Distinct signed representations

For x outside A a representation x=a+b−c is proper, meaning c∉{a,b}. Given another proper representation x=d+e−g, the B₃ identity of multisets {a,b,g}={d,e,c} forces c=g. The two unordered positive pairs then agree. A proper representation never gives a vertex, by the Sidon property. All results allow repeated positives.

For each c in a finite prefix of n sites choose an unordered pair of different positive sites among its other n−1 vertices. All n binom(n−1,2) signed outputs a+b−c are different and lie in [−H,2H]. Each already has a proper representation with unequal positives, so it cannot lie in J(A) even when the diagonal representation is allowed to use much larger outside vertices. This proves the finite bound.

## A remote extension with controlled incidental values

Start with a nonempty finite row (add a singleton if F is empty). If a prescribed integer y is missing from U(F), it is outside F as well. Let M exceed every vertex and |y| and take an integer p≥100M, as large as desired. Select one of the following two extensions.

* For an equal-positive representation adjoin p and 2p−y. Then y=p+p−(2p−y).
* For an unequal-positive representation adjoin p, 16p and 17p−y. Then y=p+16p−(17p−y).

Both extended rows are ordinary B₃. In any comparison of two triples the constant terms after expansion in p have combined absolute value ≤12M, so the coefficient of p must vanish. In the first extension the signed counts of the two new sites must be an integer multiple of (2,−1). In the second, if the signed multiplicities are h₁,h₂,h₃, vanishing of (h₁+h₃)+16(h₂+h₃) and |h₁+h₃|≤6 gives (h₁,h₂,h₃)=k(1,1,−1). After cancellation a nonzero multiplicity vector, reversing sides if needed, can only be the displayed primitive vector: twice one already needs four positive terms. To balance the lengths, it would give y equal to an old vertex or y=u+v−z with old sites. Both contradict y∉U(F). If the vector is zero, cancel identical new terms then pad the two equal-length old sums to three with one fixed old vertex and use B₃.

Likewise, every signed output involving a new site with absolute value below p/2 either cancels a positive against its negative, already giving an old site, or is precisely the prescribed y with the prescribed type. Indeed its coefficient of p must vanish, and a proper signed triple has exactly the two positive slots and one negative slot needed for the same primitive vector. In particular every *new* incidental signed output, including any new vertex itself, is beyond p/2 in absolute value. Every new positive difference also exceeds p/2; this follows directly from spacing of the new sites and their separation from F. The representation type of an old proper output is permanent.

## Diagonal construction

Use a nondecreasing divergent minorant of f and enumerate all integers. If a target is already represented, do nothing. Otherwise perform the extension of its specified type, choosing each new p larger than all previous sites and scales and with f(⌊p/2⌋) at least ten times the cube of the new number of vertices plus the initial row's finite exception count. Each stage has finite data, so this choice is possible. The row is infinite because a finite signed set cannot cover all integers. The union is B₃ by finite support and every integer is eventually represented.

Apart from the finitely many starting values, discrepancies with S arose only as incidental outputs or vertices. When examining [−H,H], let the last stage with p/2≤H have n vertices after extension. Every later stage can introduce only its correctly typed target in that interval. The previous stages collectively contribute at most n³ signed values, and the initial constants are absorbed into f(H) for all sufficiently large H. The same cutoff gives bounds n and binom(n,2) for the vertex and positive-gap counts. This proves the asserted uniform discrepancy and growth bounds.

A related classical inverse problem constructs arbitrarily sparse unique *unsigned* representation bases of the integers using signed vertices; see M. B. Nathanson, *Unique representation bases for the integers*, https://arxiv.org/abs/math/0202137 . The construction here keeps the vertices nonnegative, enforces ordinary triple uniqueness, and codes the diagonal type of the two-positive one-negative form. It does not produce positive lower cubic density.
