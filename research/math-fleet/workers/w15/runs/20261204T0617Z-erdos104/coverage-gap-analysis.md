# The coverage hypothesis is not automatic

## Finding and prior-work boundary

The full translated pair-sum coverage assumption in `StructuredFamilies.lean`
does **not** follow from taking D to be all unit-incidence displacements. It can
fail with four rational points and exactly two qualifying circles. It also
fails for every nonempty three-rich subcore of that example having positive
point degree.

This does not refute an inverse theorem restricted to sufficiently large
configurations at a fixed positive quadratic density. Such an inverse theorem
would still be a substantial open input.

Before this analysis I reread saved notes 759244, 839593, 996059, 1000538,
1015405, and the latest 1139691, together with `prior-work.md` and the current
verified helpers. Note 759244 already states the direction/pair-sum argument
conditionally. Notes 996059 and 1015405 identify missing inverse-theorem steps;
note 1139691 still calls the general problem open. No claim of a new lower-bound
construction or a solved inverse theorem is made here.

The canonical sources inspected are pinned at upstream
`618a8ba165fb9d0097808c5bf546444d1790f289`; their exact files and blobs are in
`prior-work.md`. None of the proved center extraction, peeling, fixed-chord,
localization, circumradius, or shadow-triangle lemmas supplies this global
additive coverage property. In particular, shadow edges witnessed by possibly
different circles do not identify one common translation for all direction
pairs.

## A rational four-point counterexample

Take

\[
\begin{aligned}
p_1&=(0,1),& p_2&=(16/5,1),\\
p_3&=(8/5,9/5),&p_4&=(8/5,1/5),
\end{aligned}
\]

and let P be these four points. The complete set of qualifying unit-circle
centers is

\[
C=\{c_1=(1,1),\quad c_2=(11/5,1)\}.
\]

The squared-distance table is exact:

| Center | p₁ | p₂ | p₃ | p₄ |
|---|---:|---:|---:|---:|
| c₁ | 1 | 121/25 | 1 | 1 |
| c₂ | 121/25 | 1 | 1 | 1 |

All four triples are noncollinear, with determinants ±64/25. Their circumcircle
data certify that C includes **all** unit circles through at least three points:

| Triple | Circumcenter | Squared circumradius |
|---|---|---:|
| p₁,p₂,p₃ | (8/5,−1/5) | 4 |
| p₁,p₂,p₄ | (8/5,11/5) | 4 |
| p₁,p₃,p₄ | (1,1) | 1 |
| p₂,p₃,p₄ | (11/5,1) | 1 |

Define D by the exact convention used in the verified budget:

\[
D=\{p-c:p\in P,\ c\in C,\ \|p-c\|=1\}
 =\{(\pm1,0),(\pm3/5,\pm4/5)\},
\]

where the two signs in the second group are independent. Thus D consists of six
unit vectors and is closed under negation. Its distinct nonzero sums of
distinct vectors are precisely

\[
S=\{(\pm8/5,\pm4/5),(\pm2/5,\pm4/5),
       (\pm6/5,0),(0,\pm8/5)\}.
\]

The signs in the first two groups are independent, so **|S|=12**. Translation is
injective, hence `x + S ⊆ P` would imply 12≤4. No translation works. Since D=−D,
reflecting the sum set does not repair the counterexample either.

Each center has exactly three contacts. Any unit-direction set allowing three
contacts for both centers must contain all six displayed directions, so choosing
a smaller admissible D cannot fix this example. Enlarging D only adds required
pair sums.

The exact check also enumerated every translation with positive coverage:
it must be p−s for some p∈P,s∈S, giving 30 distinct candidates. A translate covers
at most **three** distinct sums, equivalently six eligible ordered pairs out of
24. The maximum is attained, for example, at x=(2,1).

There are exactly three nonempty subcores with at least three contacts per
retained center and positive degree at every retained point: the whole
configuration and its two individual three-point circles. The single-circle
cores have three distinct eligible sums, of which at most two fit into any
translate of their three-point set. Thus finite peeling alone does not always
produce full coverage.

### Relation to the descendant hypotheses

All points lie in `[0,6)²`. Every selected circle has exactly three contacts;
its contact-chord squared lengths are 16/5 and 64/25, so every chord has length
at least 1/2 and strictly less than 2. Pair multiplicity is at most two, center
degrees equal three, point degrees are 1,1,2,2, and all coordinates are rational.
These meet the relevant *geometric side conditions* of the localized,
bounded-richness, and algebraic reductions. At ε=1/10, this particular example
also has `|C|>ε|P|²` and minimum point degree at least `ε|P|`.

However, n=4 need not exceed any descendant's unknown asymptotic cutoff N(ε).
The example invalidates an unconditional coverage inference from these local
conditions; it does not invalidate the conjectural sufficiently-large dense-core
exclusions.

The arithmetic was checked with Python's exact `fractions.Fraction`, with no
floating-point operations. The reproducible command and script hash, all triple
checks, the complete direction and sum sets, the exhaustive translation check,
and the subcore enumeration are in `coverage-gap-arithmetic.json`; the program is
`coverage-gap-arithmetic.py`. This is an exact finite arithmetic check, not a new
Lean theorem or an upstream submission.

## The quantitative obstruction

For a general three-rich unit-circle family, set n=|P|, m=|C|, d=|D|, and

\[
K_x(P,D)=\#\{(a,b)\in D^2:a\ne b,\ a+b\ne0,\ x+a+b\in P\}.
\]

The already verified helpers give

\[
3m\le nd,\qquad K_x(P,D)\le2n\quad\text{for every }x.
\]

Therefore, if n>0 and m≥εn² with ε>0, then

\[
d\ge3\varepsilon n,
\qquad
\frac{K_x(P,D)}{d^2}\le\frac{2}{9\varepsilon^2n}.
\]

These are the content of the existing `DenseDirectionObstruction.lean`, not new
formal claims here. If density is measured among the eligible pairs rather than
all of D², there are at least d(d−2) eligible ordered pairs; once d≥4 their
coverage fraction is at most `4/(9 ε² n)`.

Thus a hypothetical quadratically dense family must have vanishing global
coverage for **every** translation. The structured theorem does not show that
such a family cannot exist until an additional argument forces coverage above
this scale.

## What the incidence geometry really does force locally

There is an automatic weaker statement, which explains the gap. Symmetrize the
direction set to E=D∪(−D), and suppose the family has no diametral contact pairs.
Fix p∈P. For every incident center c and every other contact q on its circle,

\[
a=c-p\in E,\qquad b=q-c\in E,\qquad p+a+b=q\in P.
\]

Here a+b≠0 because q≠p, and a≠b because equality would make p,q antipodal.
The ordered pair (a,b) recovers c and q, so distinct choices do not collide.
Every center contributes at least two such pairs. Consequently

\[
K_p(P,E)\ge2\deg_C(p).
\]

Without symmetrizing D, this is a **pair-difference** pattern: for
d=p−c and e=q−c, one has `q=p−d+e`. It is not full pair-sum coverage of the
original D.

In a minimum-degree core this gives only Θ(n) covered pairs at a fixed point,
which is the permitted scale under the `2n` upper bound. Summing these local
counts gives only the familiar quadratic pair-count ceiling. Indeed,
`K_p≤2(n−1)` and `sum_p deg_C(p)≥3m` yield `3m≤n(n−1)`. No little-o saving appears.
The missing inverse input must force additional coherence between different
center neighborhoods, beyond this automatic local counting.

## A genuinely sufficient inverse statement, with its quantifiers

A direct candidate would assert:

> For every ε>0 there exist δ>0 and N, depending only on ε, such that every
> three-rich unit-circle family with n≥N and m≥εn², with D its incidence
> directions, has a translation x satisfying `K_x(P,D)≥δ|D|²`.

The verified theorem `size_bound_of_dense_circles_and_pair_coverage` would then
give

\[
9\delta\varepsilon^2 n\le2,
\]

contradicting arbitrarily large n. A more flexible sufficient version may retain
a subfamily C′ with `|C′|≥κ|C|` and directions D′ supporting at least three
contacts per retained center, and require `K_x(P,D′)≥δ|D′|²`. Both κ and δ must be
positive constants depending only on ε. The size bound becomes
`n≤2/(9 δ κ² ε²)`.

Positive constant coverage is stronger than necessary: any uniform lower bound
`K_x/|D′|² ≥ g_ε(n)/n` with `g_ε(n)→∞` would also beat the proved upper bound.
A lower bound merely of order 1/n does not suffice. The automatic local pattern
above reaches even that fractional scale only when the direction count is O(n);
with more directions its guaranteed coverage fraction can be smaller.

**No such inverse statement has been proved in the inspected sources.** If
unrestricted sparsity were known, the dense antecedent would eventually be
empty, so these inverse statements would hold vacuously; conversely the verified
budgets show they would imply sparsity. They are proposed formulations of the
open step, not established shortcuts around it. This agrees with the
discrete-corner/inverse-theorem warning in notes 1015405 and 1139691.

## Formal certificate

The source CoverageCounterexample.lean preserves the verified PairSumRigidity.lean body and proves the six unit directions, finite sample counts and displacements, both three-contact witnesses, and failure of translated full coverage on the four-point set. It does not enumerate every qualifying circle or optimize the partial coverage in Lean. The corrected source passed run 47292054750; source hash, complete output, and standard-axiom audit are in receipts/hosted-bb0acc9-CoverageCounterexample.json. See coverage-counterexample-manifest.json for the declarations and initial failed attempt.
