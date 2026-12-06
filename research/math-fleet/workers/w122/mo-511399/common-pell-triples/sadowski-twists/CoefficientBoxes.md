# Primitive quadratic twists of the Sadowski branch shape

Normalize the ordered roots to 0, p=46683, q=48026. Every primitive positive integral coefficient triple (A,B,C) with this ordered cross-ratio is obtained by a finite divisor parametrization below. The ordinate squareclass varies across the entire family.

The reduced-ratio and three-gcd identities below were already proved in [RationalRays.md](../../coprime-shape-rays/RationalRays.md). The reflection also appears in the [earlier Sadowski branch-origin analysis](../../sadowski-branch-origins/Research.md). Here these identities are used to exhaust the new coefficient ceiling and to group rational seed points on a common quadratic twist. Earlier searches in [ShapeBox.md](../../normalized-source-shapes/ShapeBox.md) and [CoprimeSearch.md](../../coprime-shape-rays/CoprimeSearch.md) used limits on the smallest coefficient or on the reduced ratio.

For the reduced ratio b/a=B/A write (a,b)=1 and a<b<qa/(q−p). Set d=qa−(q−p)b. Then C/A=pb/d, and the unique primitive coefficients are (at,bt,pab/G), with G=gcd(d,pab) and t=d/G. Write α=gcd(a,q−p), β=gcd(b,q), γ=gcd(b−a,p). These three divisors are pairwise coprime. Any prime dividing both a and p is a unit in d, and likewise for b and p. Thus G=αβγ. On putting a=αu, b=βv one gets

    C=(p/γ)uv,  βv≡αu (mod γ).

For any fixed ceiling C≤H, enumerate all α|q−p, β|q and γ|p. The inequality αu<βv bounds u²<(Hγ/p)β/α. The interval for v is determined by the ratio and uv ceiling, and one residue modulo γ suffices since gcd(β,γ)=1. Recheck the three gcds and gcd(a,b)=1. This covers each primitive chart exactly once, even when its reduced ratio numerator and denominator are large. Primitive scalings suffice because dividing the three coefficients by their gcd multiplies every established integral input by the same gcd. Other choices of which branch is the pole correspond to translations by the rational 2-torsion before choosing the ordered affine chart. Here the specified ordered ratio is fixed.

The rational origin on the normalized line is O=pb/(b−a). Its squarefree twist representative is the squarefree kernel of ab d(b−a), equivalently of uvt(b−a)/γ. Thus the record includes quadratic twists beyond the particular rank-five curve. Translating O by the two-torsion point above q replaces it by q+q(q−p)/(O−q); direct substitution gives the paired primitive coefficients (C−B,C−A,C). This involution preserves the coefficient ceiling. It has no fixed rational origin here since q(q−p) is nonsquare.

## Complete finite input searches

All 126204 primitive charts with C≤10⁷ were tested for x up to 65536. The 12648 of those with C≤10⁶ were tested through x=1048576. In the union, 20704395264 distinct input tests left 132 quadratic-residue survivors, each settled by an integer square root. There were four positive square incidences. All four are in the smaller coefficient region.

| A,B,C | x | Positive square root | Squarefree twist |
|---|---:|---:|---:|
| 5,176,10920 | 3 | 16652 | 10 |
| 17,407,1197 | 1199 | 119483728 | 10 |
| 3233,100064,723216 | 1840 | 1207264880889 | 93757 |
| 21488,229215,317520 | 465 | 396537726764 | 105 |

The full rational-isogeny-class proof for squarefree twist 10 also yields x=3113710215 at (5,176,10920), outside these finite input boxes. The two other twist rows are affirmative examples at the displayed input. This search bounds their additional positive inputs only in the stated boxes.

Each block of 32 consecutive positive inputs is represented by residue masks for each individual factor. XOR of the three nonresidue bits detects a nonsquare product modulo an odd prime; any zero factor passes that prime. Every surviving position is tested with exact integer arithmetic. Direct enumeration over all pairs of actual integer coefficients A<B verifies the 64 primitive charts through C=10000. A separate 1160000 direct square tests checks all 1160 charts through C=100000 at x≤1000.
