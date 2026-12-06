# Mixed pair equidistribution and a quarter-deletion bound

Let G={(a,a²,a³):a∈F_q}, in characteristic p>3. For every w outside G and every deletion of xq points, the number of surviving five-distinct-parameter witnesses to
```
w + γ(b) + γ(c) = γ(e) + γ(f) + γ(g)
```
is at least
```
q²(1−x)(1−4x)/12 − O(q^{7/4}).
```
All constants are absolute. Hence any subset of more than (3/4+ε)q curve points has the full curve as its unique maximal B₃ completion when q is sufficiently large in terms of ε. The earlier [disjoint packing result](MomentCurveUniqueCompletion.md) additionally gives (1−o(1))q/5 vertex-disjoint witnesses for each outsider. This improvement in deletion resistance uses their pair incidences.

## Positive and mixed pair relations

Use the affine coordinate change induced by t↦t−w₁ to set w=(0,2U,−3V), where (U,V)≠(0,0). It carries the point γ(t) to γ(t−w₁) and preserves the five-site equation: the coefficients of the signed curve points add to one, matching the one translated outsider. The following graphs record *simple* witnesses. Each distinct pair of specified site roles determines at most one witness by three-term uniqueness, as proved in MomentCurveUniqueCompletion.md.

For two positive parameters a,b, the third positive c must solve
```
(ab+U)c+U(a+b)+V=0.
```
Indeed the elementary symmetric coordinates of γ(a)+γ(b)−w are m=a+b, D=ab+U, E=U(a+b)+V. On adding γ(c), a two-point moment vector must have third elementary symmetric coordinate E+cD=0. If D≠0 it is a genuine pair exactly when its quadratic discriminant is a square. Multiplying by D² gives
```
F₊₊(a,b)=(mD+E)²−4D³ = [(a+b)(ab+2U)+V]²−4(ab+U)³.
```
For a positive a and a negative b the remaining slots similarly solve γ(e)+γ(f)=w+γ(b)−γ(a)+γ(c). Here m=b−a, D=a²−ab−U, E=−V−Ub−aD and F₊₋=(mD+E)²−4D³.

For both graphs the zero-denominator locus has O(q) pairs. The zero-discriminant locus also has O(q) pairs by the squarefree row calculation below. Equal parameters between the five slots discard only O(q) further incidences. Indeed an improper equality reduces to the unique possible proper signed triple w=γ(s)+γ(t)−γ(u) and an arbitrary common parameter. In a proper equality with a repeated positive site, fixing that site leaves a unique proper one-positive, two-negative representation; fixing a repeated negative site leaves a unique positive triple. Thus each adjacency matrix differs from (1+χ(F))/2 on O(q) entries in total, independently of w; here χ is the quadratic character with χ(0)=0.

## The two fixed-positive matrices

For a≠0 put C=Ua²+Va−U², and
```
P_a(z)=(z²+a²z+C)²−4a²z³.
```
In both graphs the polynomial identity a²F(a,b)=P_a(z) holds, with z=ab+U in the first and z=a²−ab−U in the second. It follows directly by substituting the respective m,D,E. All but at most seven a give a squarefree quartic in b: exclude a=0, C=0 and 16C+a⁴=0. The polynomial C is not identically zero since (U,V)≠(0,0). Over the algebraic closure, set z=s². A root of P_a is obtained by choosing one sign of s such that (s²−as)²=−C. There are four distinct solutions s to the latter equation unless C=0 or 16C=−a⁴. Opposite s and −s cannot both occur when aC≠0, since subtracting their two squared equations gives 4as³=0. Thus their squares are four distinct roots of the quartic.

For each remaining a, at most a bounded number of other good rows a′ have F(a,b)F(a′,b) square up to a constant. Such a pair of squarefree quartics must have identical roots. In the positive-positive matrix, at each fixed b₀ the polynomial F(a′,b₀) is nonzero and has degree at most four in a′. For b₀≠0 this follows from its leading coefficient b₀², and for b₀=0 the expression is (2Ua′+V)²−4U³, nonzero as (U,V)≠(0,0). In the mixed matrix write E_b=−V−Ub and D=a²−ab−U. There is a second expression
```
F₊₋=(b²+4U)D²+2(b−2a)E_b D+E_b².
```
At fixed b₀ this is nonzero of degree at most four in a unless b₀²+4U=E_b₀=0. There are at most two such columns over the algebraic closure, while each good row has four distinct roots. Fixing a nonexceptional root therefore bounds the number of correlated a′ by four in both matrices.

The quadratic-character sum in b of a product of two uncorrelated rows is O(√q). One can remove the repeated factors of its degree-at-most-eight polynomial, changing at most four terms. The remaining nonsquare character sum has the Hasse–Weil bound for the smooth hyperelliptic curve of genus at most three. Equivalently this is the usual multiplicative-character Weil bound. Each of the O(q) exceptional row pairs costs at most q. For any sets S,T⊆F_q, Cauchy–Schwarz and summation in all columns give
```
|Σ_{a∈S,b∈T} χ(F(a,b))|²
  ≤ |T| Σ_b |Σ_{a∈S}χ(F(a,b))|²
  ≪ q(q²√q+q²).
```
Both signed incidence graphs consequently have (1/2)|S||T|+O(q^{7/4}) ordered incidences in every rectangle. [Quadratic character estimates and the Weil bound](https://people.cs.uchicago.edu/~laci/papers/span1.pdf#page=14)

## Counting witnesses after deletion

Let R denote the omitted parameters, |R|=xq. The total number of simple witnesses is q²/12+O(q^{3/2}) and every vertex has degree at most 5q/12+O(√q), by MomentCurveUniqueCompletion.md. In a particular witness let r and s be its number of deleted positive and negative vertices. The indicated sum of degrees counts a hit r+s times. For 0≤r≤3, 0≤s≤2,
```
max(0,r+s−1) ≥ (4/9)[binom(r,2)+rs].
```
The inequality is immediate on the twelve integer pairs (the maximum ratio is 9/4 at r=3,s=2). The sum of binom(r,2) is the number of unordered positive-positive incidences in R², equal to x²q²/4+O(q^{7/4}); the sum of rs is the number of oriented positive-negative incidences there, equal to x²q²/2+O(q^{7/4}). Correcting the overcount therefore adds at least x²q²/3+O(q^{7/4}) to the naive survivor estimate. Combining the terms gives the claimed (1−5x+4x²)/12 main coefficient.

The [finite incidence test](moment_curve_pair_incidence.js) independently constructs actual triples and then checks both exact signed pair predicates and the shared quartic transformation on every pair across eighteen field/outsider choices. Its [receipt](receipts/moment-curve-pair-incidence.json) records the graph sizes.
