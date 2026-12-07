# Full polynomial lifts of the parabola through degree six

For every prime p≥11 and every f∈F_p[t] of degree at most six, the p points

    X_f = { (x,x²,f(x)) : x∈F_p }

form an ordinary B₃ set in the additive F_p³ exactly when f is cubic with nonzero cubic coefficient. In particular each admissible full chart in this degree range is obtained from the usual cubic moment curve by an invertible affine transformation preserving the first two coordinates. The result concerns full parameter domains. A proper seven-point subset at p=11 can admit a noncubic lift, as checked in PhysicalSidonProjectionSlices.md.

## Opposite triples with equal first two moments

Choose a,b and c=−a−b, with e₂=ab+ac+bc=−(a²+ab+b²) and e₃=abc≠0. About any centre t the triples of field parameters {t+a,t+b,t+c} and {t−a,t−b,t−c} have the same first and second power sums. Their multisets are distinct: a three-element multiset invariant under negation in odd characteristic has a zero. The third-coordinate difference for any degree-at-most-six f is

    e₃ [ f'''(t) − (e₂/12) f⁽⁵⁾(t) ].

Indeed the odd Taylor terms survive, the first-power sum vanishes, and Newton's identities give a³+b³+c³=3e₃ and a⁵+b⁵+c⁵=−5e₂e₃. All needed factorials are invertible at p≥11.

For degrees zero, one or two the difference vanishes for every admissible triple. In degree four f''' is a nonconstant affine map; take its root and again the difference vanishes. In degrees five or six the two derivatives f''' and f⁽⁵⁾ are nonzero polynomials whose combined zero sets have at most four elements. Choose t at which both are nonzero and prescribe e₂=12f'''(t)/f⁽⁵⁾(t)≠0. For every nonzero r, the equation a²+ab+b²=r has p−χ(−3) affine solutions, with χ the quadratic character. To see this, complete the square as (2a+b)²=4r−3b² and sum 1+χ(4r−3b²) over b. For nonzero u the identity ∑_b χ(b²−u)=−1 follows by counting (b−y)(b+y)=u. At most six solutions have ab(a+b)=0, two on each of the three lines. Since p−1>6, one can realize the prescribed nonzero e₂ with e₃≠0, producing a genuine three-sum collision. Finally for a nonzero cubic, the first two power sums and the third coordinate determine the third power sum. Newton's identities recover the unordered field triple with multiplicity. This proves both directions.

## Complete small-prime function census

For p=5,7,11,13 we additionally enumerated **all functions** f:F_p→F_p, modulo adding a degree-at-most-two polynomial and multiplying by a nonzero scalar. Every admissible full-domain f in these four fields is cubic. No all-degree classification for larger primes is inferred.

Subtract the unique quadratic interpolating f at 0,1,2. These operations preserve B₃ because candidate collisions are already equal in their first two moments, as well as in their number of terms. Scale the first nonzero remaining value to one, if present. Enumerate every unordered parameter triple with repetition, group by the first two power sums, and exclude the one linear equality of f-values for every two distinct triples within a group. Each exclusion is tested when its last nonfixed input becomes known; a nonzero coefficient is invertible. For each p this exhausts the normalized function space through a finite search tree. The respective constraint counts are 10,42,220,442 and the total visited search nodes are 3,7,1219,13527. Each case has exactly one surviving normalized function, the cubic t(t−1)(t−2)/6. It follows that exactly (p−1)p³ full functions work in each field. The count uses distinct functions; p≥5 ensures low-degree polynomials are distinct as functions.

For the original Erdős 41 problem this classifies which full low-degree projected-parabola donors can occur as true field charts. Applying the physical test still requires the ordinary integer displacement condition; the polynomial classification by itself neither implies that condition nor makes it hold in a general integer B₃ row.

A second exhaustive method performs the actual three-coordinate modular triple test separately for every unnormalized function at p=5,7. It finds exactly 500 of 3,125 and 2,058 of 823,543 respectively. It uses neither the linear hyperplane pruning nor any affine or scalar normalization. The conic count, including a nonzero-product solution at every nonzero level, is also checked at 16 primes from 11 through 71.
