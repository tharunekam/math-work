# Coefficient-free sharp occupancy tail comparison

Scope: disjoint cleanup claim 1b481e57f899926382e31915fed079b4ebca704a. Pinned predecessor: ceee14c1ba614edaadb9ab7cc9323e7cdea383d7, occupancy-pairwise-slope-20261209/README.md and verify.py (blob 9f50a4f0b7e635d1a11647c2325b7ebb1ad1c2a7). The original native ForwardOccupancy step is unchanged. Original graph constructions retain attribution to Stacey, Weidl, Ranđelović, @ordinarybob and the W842 contributors. This is a mathematical support packet, not a registered proof or new coloring range.

## Theorem

Let E,r be positive integers, r <= 7E-5. For real x>0 put B_j=5r+7E-6+j, j=1,...,6. Define

L(x)=log(1+r/x),
J_j(x)=log(1+r/(6x+B_j)),
H(x)=3 sum_j J_j(x)/L(x).

Then H is continuous and strictly increasing, from limit 0 at x=0 to limit 3 at infinity. In particular H(x)>=2 is an upper interval with exactly one boundary. With x=q-E+1-r this inequality is precisely the sharp abstract-pattern occupancy comparison from the predecessor:

x^2 prod_j(6x+B_j+r)^3 >= (x+r)^2 prod_j(6x+B_j)^3.

Thus a single exact positive evaluation at an integer q certifies every larger order. A negative evaluation at q-1 certifies minimality (if q-1 is in the admissible domain). No shifted degree-20 polynomial coefficient test is needed under the displayed hypothesis.

## Proof

For x>0, L(x)=integral_0^r 1/(x+s) ds and J_j(x)=(1/6) integral_0^r 1/(x+(B_j+t)/6) dt. For y>x, a>=s, the identity

(x+a)(y+s)-(x+s)(y+a)=(y-x)(a-s)

gives (x+a)/(y+a) >= (x+s)/(y+s). All denominators are positive. Here a=(B_j+t)/6 >= r >= s, since B_j>=6r by the hypothesis. The inequality is strict whenever a>s, which holds on the interior of the rectangle. Cross-multiplication and integration over both s,t in [0,r] yield J_j(y)L(x)>J_j(x)L(y). Division by the positive L(x)L(y) proves strict increase of J_j/L. Summing proves strict increase of H. Continuity follows from the logarithm. As x approaches zero, L diverges while each J_j stays bounded because B_j>0. As x approaches infinity, xL(x) tends to r and xJ_j(x) tends to r/6 (e.g. squeeze each integrand between its endpoint bounds after multiplying by x). Therefore H tends to 3. The intermediate value theorem gives a unique boundary with value 2.

Finally exponentiate 3 sum_j J_j >= 2L and multiply positive denominators to obtain the displayed integer comparison. Substitution of M=6q+E and N=q-E+1 gives 6x+B_j=M-r+j, x=N-r. By the predecessor's exact extremal pattern theorem, this suffices for all fixed nonnegative weighted sums with admissible counts. This does not address variable weights or actual probability bounds below existing cutoffs.

## Exact replay

Run node verify.mjs. Binary search uses only direct BigInt product evaluations, no floating log or polynomial comparison. For E=74 the condition permits r=1..513; all 214 previously published cutoffs are reproduced via the coefficient certificates and aggregate saving 36120, and another 299 abstract sample sizes are covered. The polynomial cross-check is separate from the binary search. Each row includes a strict failure immediately below its cutoff, with positive evaluations at five larger orders as a regression (the theorem, not these samples, certifies the infinite tail). The cross-ratio identity is checked on integer parameters independently. The exact output is replay.json.

No Lean kernel acceptance is asserted. The integral proof requires formalization; independent review and owner integration remain required. The 299 additional abstract rows are not claimed to occur in a graph construction or improve a global sufficient color ratio.
