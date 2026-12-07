# The seven nonneutral 2-cover classes have no 2-adic odd-target abscissa

Fix j=26069, t=6j, c=210768−2j³+2j, E:y²=x³−t²x+t³c. A normalized odd-target solution has x=−tz with odd z, hence v₂(x)=1. This note excludes that condition over all seven nonneutral global 2-Selmer classes. The [neutral doubling obstruction](../parity-rank/README.md) uses the integral short model and is also summarized below. With the native complete 2-Selmer basis this excludes the entire signed midpoint j=26069, or a+b=26068 in the original pyramidal indices, regardless of height. It does not require resolving the Mordell–Weil rank interval [1,3].

The native `maps.json`, `export.gp`, `compose.gp` and `run.log` in this directory are pinned at **8fe60e31ba2c7d059cc8f1dde5e2419f5b6c7537**. PARI ell2cover gives three generators of the 2-Selmer group on the irreducible cubic-field branch. The composition routine enumerates masks 1 through 7, multiplies the corresponding Kummer elements in K=Q[θ]/(θ³−t²θ+t³c), parametrizes the resulting conic, and verifies the rational identity G−θF=αV². The known point P lies on one of these classes and serves as a nonneutral control. The rational torsion of this E is trivial. For the complete local argument the relevant external input is the native Selmer basis. [PARI reference, ell2cover](https://pari.math.u-bordeaux.fr/dochtml/html/Elliptic_curves.html#ell2cover).

## Exact rational model changes

For each original row (F₀,G₀,B₀) the certificate gives a nonsingular two-by-two integer matrix M, positive integer square e, and smaller integral quartics F,G of increasing first-variable degree. The certified identities are
```
F₀(M(s,v)) = e F(s,v),        G₀(M(s,v)) = e B₀ G(s,v).
```
In particular the transformed abscissa is x=G/F and the auxiliary equation is w²=F. The independent verifier checks each determinant is nonzero, checks the scale is a square and tests the identities at five distinct arguments, sufficient in degree four. An invertible rational change of projective parameters is also invertible over Q₂ even when its determinant is even. A transformed point over Q₂ can always be represented by a primitive pair (s,v) over Z₂. Rescaling the pair by a common scalar rescales F and G by a fourth power and w by a square.

For v₂(x)=1 there is an odd 2-adic u with x=2u, so modulo eight G is either 2F or 6F. Also F=w² is 0,1 or4 modulo eight. Each reduced model tests all 48 primitive pairs in (Z/8)², even when its two polynomial values both reduce to zero. Across the 336 tests, zero rows satisfy both requirements and zero rows have the ambiguous pair (F,G)=(0,0). Models 1,2,5,6 already fail modulo four. The remaining models 3,4,7 fail modulo eight. ReducedCovers.lean gives exact finite tests and verifies their integer coefficients reduce to the displayed rows.

## Independent cubic-field class audit

On each reduced row let H=G−θF and let α be its top s⁴ coefficient. The verifier checks, in K[s,v], that 64α³H is the square of the quadratic with coefficients 4αh₂−h₃², 4αh₃ and 8α², where h₂,h₃ are the s²v² and s³v coefficients of H. Thus H/α is a square. The three pairs (p,θ̄)=(23,5),(31,20),(43,32) give simple degree-one roots of the cubic at good primes. All seven α specialize to nonzero residues at each such place. A square ratio of two global Kummer representatives must specialize to a square ratio where both are units. The respective nonsquare bits, taken in mask order 1 through 7, are
```
23:  0 0 0 1 1 1 1
31:  1 1 0 0 1 1 0
43:  0 1 1 1 1 0 0.
```
The three basis masks 4,3,6 are linearly independent modulo two. The resulting seven columns are distinct and nonzero. This separately checks that no class was lost by repetition or trivialization. Exhaustiveness comes from the native three-generator Selmer calculation together with the exact product identities, not from the three residue characters in isolation.

## Neutral class and local positive control

For j odd the raw short coefficient t has v₂=1 and b=t³c is divisible by 64. Every nonidentity double on E(Q₂) has a nonintegral abscissa. Points already in the formal group stay there when doubled. If v₂(x)=0, the numerator of the duplication formula (x²+t²)²−8bx is odd while its denominator 4y² is even. If v₂(x)≥2, the numerator has valuation four and y²=x³−t²x+b is divisible by sixteen. If v₂(x)=1, x=2u and t=2v with u,v odd, hence y²=8u(u²−v²)+b is divisible by 64, and the numerator has valuation six. Finally y=0 doubles to the identity rather than a finite abscissa. The neutral Kummer class can therefore have no integral odd-target abscissa.

Local odd solutions on the *curve* really exist. Take r=0, and Hensel-lift z=1 for z³−z−c: its value is divisible by sixteen and its derivative has valuation one. This gives odd z in Z₂, for example z=398481 modulo 2²⁰. The excluded condition concerns images of globally admissible Selmer classes at two; the curve itself has 2-adic odd points.

Run `python3 check-reduced.py` in this folder. It uses the original map file, the reduced certificate and integer arithmetic only. The finite residue and character statements are also isolated in ReducedCovers.lean. This is a complete fixed-j obstruction; the original three-variable existence problem still needs a witness.
