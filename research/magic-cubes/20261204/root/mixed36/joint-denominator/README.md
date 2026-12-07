# A lower bound of more than 2.88 × 10⁷⁴ decimal digits for the denominator of any new column on the minimal strip

Fix the two known cube-root columns (2,9,33) and (15,16,34). Write a positive rational candidate for a third column as (x,y,z)=(X/q,Y/q,Z/q), q>0 an integer. The two prescribed differences are y³−x³=721 and z³−x³=35929, hence z³−y³=35208. If the column differs from both old columns then the decimal representation of q must contain **at least 288517348912933312362568502119886731549277881048863748445180538456116678568 digits**. This bound applies to every other positive column on this specified strip. Other primitive strips are separate problems.

## Combining all three rational groups

For each of the three difference curves use its two [full basis generators](../direct-mw-bases/) from the known columns. An unknown column gives six integer coefficients. Write O=(0,0,0,0,0,0), U=(1,0,1,0,1,0), V=(0,1,0,1,0,1). The [base certificate](../coupled-mw-base/) proves that every coefficient tuple is congruent to one of O,U,V modulo 12.

For each selected good prime p≡2 mod3, cubing permutes the residue field. There are p finite triples (x,y,z) indexed by x, and precisely one projective triple at infinity. Each direct Fermat group has p+1 points. The programs exhibit a point of order p+1 and enumerate its complete orbit instead of assuming cyclicity. If the local logarithms of the two basis points for one axis are A,B, put g=gcd(p+1,A,B). A candidate finite-field logarithm w must be divisible by g. For coefficient residues (i,j) modulo m, the precise allowed coset consists of w satisfying

    w/g ≡ i(A/g)+j(B/g) mod gcd(m,(p+1)/g).

This checks every possible lift of the prescribed coefficient residues. A candidate six-tuple is retained only if some single projective triple accounts for all three cosets simultaneously at each test prime. This last condition is stronger than three unrelated cube tests.

First test all 5⁶ classes. Only O,U,V remain modulo 5. Next, for every prime ℓ≤97 including ℓ=5, test **all lifts** of each of these three mod-5 classes modulo 5ℓ. Exactly O,U,V survive in every component. All components share the mod-5 label, so these three choices agree when the Chinese remainder theorem combines them. The independent mod-12 conclusion is aligned via the common mod-2 class with the test at m=10. Consequently every rational column tuple belongs to O,U or V componentwise modulo

    M = lcm(12, {5ℓ : ℓ prime, ℓ≤97}) = 10·97# = 23055679639455184247531021473317560700.

## Converting coefficients into a denominator

For a new finite column its first coefficient pair cannot actually equal the selected pair (0,0), (1,0) or (0,1). One is the point at infinity; either of the others already fixes x and y and hence the unique rational z. Its coefficient maximum therefore exceeds or equals M−1. On the d=721 curve the [certified height matrix](../coupled-mw-height/) is strictly larger than (5/8)I as a quadratic form. Hence hhat(P)>(5/8)(M−1)². On the short curve the rational abscissa is 8652q/(Y−X). The difference-of-cubes equation gives 0<Y−X<∛721·q, so its reduced logarithmic height is at most log(8652q). The Voutier–Yabuta height comparison gives hhat(P)<h(x(P))/2+0.28. Combining yields

    log q > (5/4)(M−1)²−10.

Using only log(10)<2.303 and exact integer arithmetic gives the decimal-digit lower bound above. It is a lower bound on any possible denominator, with no assertion that such a denominator exists.

## Replay

`node search.cjs` reproduces `primary.json` using a common reduced Fermat curve, sparse lists of compatible coordinate pairs, and exact triple checks. `node independent.cjs` reproduces `independent.json` by generating the three original short Weierstrass groups directly, choosing generators in the reverse abscissa order, constructing all three coordinate maps, and intersecting bit sets. The 26 components comprise 352 prime tests with largest prime 32573. `node summarize.cjs` checks the common residue support, the least common multiple and the digit arithmetic and reproduces `summary.json`. The sibling mod-12 proof is an additional prerequisite.

The [earlier weighted-gap computation](../../../algebra2/rank_six_audit.md) already established rank six for the 3-isogenous companion of the common quotient. The coefficient computations above use the three rank-two models directly; the fourth elliptic factor is not an input to this lower bound.
