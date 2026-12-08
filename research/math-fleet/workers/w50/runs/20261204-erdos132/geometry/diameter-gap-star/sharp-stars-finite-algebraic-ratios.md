# A finite exceptional set of diameter ratios for sharp disconnected stars

Assume sharpness d+m=n+8 for two vertex-disjoint diameter stars and second distance one. Every possible one-rare-distance configuration has a diameter D algebraic over the rationals of degree at most 336. In fact D lies in a fixed finite set, independent of n. The proof covers every order outside this set. The symmetric low-leaf case has already been eliminated at every D, and the proof below uses asymmetry only when removing its known factor.

By [the crossing bound](short-proper-leaves-sharp-stars.md), D≥√2 or n≥29 is settled. For n≤27, fourteen distances would require thirteen nonrare classes with at least n+1 edges each, but the total number of pairs is at most 13n. At n=28, those thirteen classes and at least four diameter pairs require 381 pairs, exceeding 378. We therefore need fourteen distinct distances for the eight sites below.

## Eight actual sites and sixteen distance functions

Write λ=arccos(D/2), k=tan(λ/2)/√3, T=tan(θ₀/2)/√3 and z=(D−1)/(D+1). These are positive and

    D=2(1−3k²)/(1+3k²),    tan(φ₀/2)/√3=z/(3T).

The last identity is the [low-leaf trapezoid relation](seven-diameters-two-disjoint-stars.md). The ordinary sites x,y and the four fixed endpoints a,c,u,v are the six points in the [axial switch proof](seven-diameters-finite-cutoff.md). Add the two low leaves b and d₀. For arithmetic, represent a real point by (X,Y) with physical ordinates (X,√3 Y). For a scale L the squared distance numerator is (ΔX)²+3(ΔY)².

Put G=1+3k², N=2(1−3k²), W=N²−G², L=6G², S²=3(4G⁴−W²), and choose the positive real S. The scaled fixed points are

| Site | X | Y |
|---|---:|---:|
| a | 0 | 0 |
| c | L | 0 |
| x | L/2 | L/2 |
| u | L/2−3W | 12Nk |
| v | L/2+3W | 12Nk |
| y | L/2 | 12Nk−S |

Use the six squared distances of ac, av, ay, xu, xy and uv. For each target P in c,x,u,v,y add the squared distance from b to P and from d₀ to P's mirror in the perpendicular bisector of ac. These are sixteen labeled rows. Put R=DL and h=R²+X²+3Y². The numerator for bP in the common units L² is

    [h−2RX−12RY T+3(h+2RX)T²]/(1+3T²).

The mirrored leaf row substitutes z/(3T) for T. All sixteen are actual pair distances. Coincidences correspond exactly to vanishing of some of 120 pair-difference numerators, after cancelling common equal denominators. All coefficient operations are in the integer polynomial ring Z[k,S]/(S²−3(4G⁴−W²)). Its fraction field is quadratic over Q(k) because the radicand at k=0 equals −15 and cannot be a rational-function square.

## Removing known impossible parameter values

The [integer and finite-field checker](sharp-stars-generic-rank.mjs) constructs each difference exactly. It carries out polynomial pseudo-division in T only when the remainder is identically zero in that coefficient ring. The discarded factors are:

- T=0 and the denominators of either finite half-angle formula.
- Either low leaf equal to the high leaf of its own family (T=k or z/(3T)=k).
- Equality of the two low angles (T²=z/3), already proved separately.
- Either low angle differing from λ by ±π/3. The four corresponding linear factors follow from tan((λ±π/3)/2)/√3=(3k±1)/(3(1∓k)). The actual angles lie strictly between 0 and λ<π/3, so none of these factors vanish.

Hence an actual nonsymmetric coincidence forces its reduced difference to vanish. The largest T-degree is four. In the coefficients A(k)+B(k)S the largest weighted degree max(deg A,4+deg B) is 21. Assigning weight four to S is compatible with reduction by its degree-eight square.

## A nonzero eliminant for every possible three independent coincidences

Specialize k=2 modulo the prime 1009 and S=113. All 120 reduced polynomials retain their full T-degrees and remain nonzero. The [complete replay](sharp-stars-generic-rank-replay.json) finds 23 pairs with a nonconstant gcd and only three triples sharing a root over the algebraic closure of this finite field. All three triples are cycles on three row labels. No three edges forming a forest share a root.

If there are ≤13 distinct values among the sixteen real rows, take spanning trees of their equality classes. At least three independent edges in this forest give a triple of reduced polynomials F,G,H vanishing at the actual T. For each such forest triple there is a fixed nonzero integer polynomial E(k) of degree at most 336 which then vanishes at the actual k:

1. If a member is a nonzero constant in T, its norm in S gives E. Its modular specialization is nonzero.
2. Otherwise their specialized gcd is one. Among the integers 0≤j≤deg F one can choose j such that the specialized F and G+jH have no common root: each distinct root of F excludes at most one j, because G and H do not vanish together there. The field has more than deg F distinct choices. This argument also handles G+jH becoming constant.
3. Form the resultant of F and G+jH in T over the integer coefficient ring. Its specialization is nonzero. Even if the second polynomial drops degree on specialization, the first one keeps its leading coefficient; specializing the padded resultant then only introduces a nonzero power of that leading coefficient. The actual common root forces this resultant to vanish at the real k and chosen S.
4. The resultant has weighted degree at most (deg F+deg(G+jH))·21≤168, and its nonzero quadratic norm E(k) is an ordinary integer polynomial of degree at most 336.

There are finitely many labeled forests, so their nonzero eliminants have only finitely many possible real k. The ratio D is a rational function of k and therefore has degree at most 336 whenever k does. This argument gives no uniform claim that the exceptional real algebraic roots satisfy the required geometry. Removing all those roots remains a separate finite task.

The checker uses native JavaScript integer arithmetic over the polynomial coefficient ring and small exact residues modulo 1009. It is a finite algebraic certificate and has no Lean kernel receipt. Reproduce with `node sharp-stars-generic-rank.mjs` and compare stdout with the recorded JSON.
