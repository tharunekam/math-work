# Strict positivity of every cumulant for every rectangular three-matching

Let C be the minimum total cost of three pairwise vertex-disjoint edges in the complete bipartite graph with sides of sizes m and n. Each of its mn edge costs is independent and rate-one exponential, and m,n≥3. Every cumulant of C is strictly positive, at every integer order. It suffices to prove this for Y=(mn/3)C, since ordinary rescaling by a positive constant preserves cumulant signs.

The proof sharpens Wästlund’s comparison with Janson’s cubic when m,n≥4, then uses the exact unit poles when a side equals three. Wästlund’s Conjecture 10 asks for positivity at all ranks. His Proposition 15 established rank-three zero-freeness. The result here establishes the rank-three cumulant assertion. [Original article, §4.2–4.3](https://arxiv.org/html/2602.07563v1)

An earlier W08 research note in this project proves strictly positive cumulants at every order when the larger side is at least 1024k⁴, improved to 1024k³ if the smaller side equals k. The archived independent review reconstructed its estimates. This already implies fixed-rank finiteness of possible exceptions. The comparison here gives the stronger all-board conclusion at k=3, including smaller rectangles outside those cutoffs. [Original quantitative proof](https://github.com/tharunekam/math-work/blob/c553f8934821ffbee3e332ab45d1e6b2c5a12ac5/research/math-fleet/workers/w08/runs/20261203T2155Z-resume/wastlund/analytic/rectangular-positive-cumulants.md) · [Archived mathematical review](https://github.com/tharunekam/math-work/blob/94fb636f28fd1e9e3c1ad23e5115e78c4fd1b53b/research/lefttosolve/arxiv-2602.07563/reviews/20261204-46723-intake/wastlund-prior-review/rectangular-review.md)

## The cubic and six pole factors

Write N=mn and let t denote the original transform variable. By equations (36)–(39), we can take the numerator, up to a nonzero constant, to be

\[
 P(t)=J(t)-t^2,\qquad J(t)=(N-2t)((m-1)n-t)(m(n-1)-t).
\]

The full six denominator factors are proportional to

\[
 (N-3t)((m-1)n-2t)(m(n-1)-2t)
 ((m-2)n-t)((m-1)(n-1)-t)(m(n-2)-t).
\]

The displayed expansion of J in equation (38) prints +2t³, whereas the displayed factorization gives −2t³. Wästlund’s comparison uses the factored expression and the difference t². An independent symbolic derivation from his recurrence (41) gives the normalized transform exactly as N(m−2)(m−1)(n−2)(n−1)(J−t²) divided by the displayed product. This also fixes the overall normalization, whose value cancels from the logarithmic derivatives. [Equations (36)–(41)](https://arxiv.org/html/2602.07563v1#S4.SS3)

In the variable z=3t/N the denominator’s six reciprocal roots are

\[
 1,\quad \frac{2m}{3(m-1)},\quad\frac{2n}{3(n-1)},\quad
 \frac{m}{3(m-2)},\quad\frac{mn}{3(m-1)(n-1)},\quad\frac{n}{3(n-2)}.
\]

Call these positive numbers α. Let γ denote the three reciprocal roots of the normalized numerator, counted with multiplicity. The Taylor series at zero of the logarithm gives, for every p≥1,

\[
 \frac{\kappa_p(Y)}{(p-1)!}=\sum_{\alpha}\alpha^p-\sum_{\gamma}\gamma^p .
\]

The identity holds for the displayed unreduced factors because any common root occurs on both sides of the subtraction. The sum over γ is real by conjugation, and is bounded above by the sum of |γ|^p. [Wästlund, equation (35)](https://arxiv.org/html/2602.07563v1#S4.SS2)

## A larger zero-free disk for m,n≥4

Take x=5/12. Every factor of J achieves its smallest absolute value on the circle |t|=xN at the positive real point xN. Indeed x<1/2 and x<1−1/m,1−1/n. Thus

\[
 \frac{\min_{|t|=xN}|J(t)|}{(xN)^2}
 =\frac{mn(1-2x)(1-1/m-x)(1-1/n-x)}{x^2}
 \ge\frac{16(1/6)(1/3)^2}{(5/12)^2}
 =\frac{128}{75}>1.
\]

Rouché’s theorem gives J−t² and J the same zero count in the disk. Every zero of J lies strictly outside it. Consequently the three normalized reciprocal roots satisfy |γ|<4/5. This improves the unit radius to 5/4 for the normalized rank-three transform when both sides are at least four.

The six pole contributions are bounded below by

\[
 L_p=1+2(2/3)^p+3(1/3)^p.
\]

For p≥5, the three zero contributions have sum smaller than 3(4/5)^5=3072/3125<1. For the four remaining orders the exact differences are positive:

| p | L_p−3(4/5)^p |
|---:|---:|
| 1 | 14/15 |
| 2 | 68/225 |
| 3 | 566/3375 |
| 4 | 10292/50625 |

This proves κ_p(Y)>0 for every order simultaneously.

## A side of length three

By symmetry take n=3. Among the six positive values α there are at least three units, and every α≤1. The latter inequalities also follow from the general representation α_ij=(i−j)m/[i(m−j)]≤1 because j(m−i)≥0. Wästlund’s Proposition 15 places every numerator zero outside the closed unit disk, and its proof applies to the displayed cubic itself. Equivalently it suffices to use the weak bound |γ|≤1, including any common factors. The sum of the zero contributions is at most three. The sum of the pole contributions is strictly greater than three at every finite p because the three remaining α are strictly positive. This completes the proof for all feasible rectangles. [Proposition 15](https://arxiv.org/html/2602.07563v1#S4.SS3)
