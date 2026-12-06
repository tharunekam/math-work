# Unique untagged completion and disjoint five-site obstructions

Let K=F_q have characteristic p>3, and let G={(a,a²,a³):a∈K}. Every subset E of G with more than (4/5+ε)q sites, for fixed ε>0 and all sufficiently large q, has **G as its unique maximal B₃ completion inside K³**. The quantifiers are uniform in the field characteristic, the deletion, and the choice of outside point.

More strongly, for every w∉G, there are (1−o(1))q/5 disjoint five-element subsets of G, each with a partition into three positives and two negatives such that the signed sum equals w. No packing of five-element subsets can use more than q/5 of them. These are ordinary additive triples in K³ without a tag.

There is also a finite deletion bound. If the number t of deleted points obeys
```
t < (q−3)(q−7−2√q)/(5q+10√q+69),
```
and the numerator is positive, every outsider creates a nontrivial triple equality on adjoining it to G minus these t points. Positive and negative summands in each witness are disjoint; the finite estimate allows repetitions within a side. The earlier exact deleted two-pair complement gives the sufficient cutoff 8t<q−3−2√q, which can be more useful at small q. [Exact deleted complement](MomentCurveGraftRigidity.md)

## Counting positive appearances

Write γ(a)=(a,a²,a³). A witness for w has form
```
w+γ(b)+γ(c)=γ(x)+γ(y)+γ(z).
```
Each side's parameters are unordered. A proper witness has disjoint positive and negative supports. A simple witness has five distinct parameters. Proper signed triples γ(i)+γ(j)−γ(k), k different from both positives, are unique in their signed value. Indeed two proper representations cross-add to a three-term equality; B₃ first matches the negatively distinguished parameter on one side, hence on both, and then matches the positive multiset.

Fix a positive parameter a. If w−γ(a) is a vertical vector, there are no proper witnesses with this a. If it is a secant γ(i)−γ(j), all its two-pair representations contain a common term, also producing no proper witness. The first two coordinates specify at most one vertical exception; proper signed triple uniqueness gives at most two secant exceptions, as w∉G.

For every other a, the two-pair count N of w−γ(a) satisfies
```
(q−3−2√q)/4 ≤ N ≤ (q+5+2√q)/4.
```
For first displacement coordinate A≠0 this is the simultaneous-square calculation of the two translates f=y²+κ and g=(y+A)²+κ, with κ≠0. The lower bound is in the exact complement proof. For the upper bound, the square indicator is (1+χ(v)+1_{v=0})/2; there are at most four roots counting the two quadratics, with total zero-root correction at most eight when the roots are disjoint, and at most eight also when a root is shared. In the shared-root case, the total correction is at most seven (the two shared-root terms have size one each and their product contributes one); the quadratic-character sum of the product is at most zero. In the disjoint case the quartic character sum is −1±2√q because its smooth genus-one model has two rational points at infinity. For A=0, B≠0 the two discriminants are y and y+2B; the square indicator gives N=(q+1+χ(2B)+χ(−2B))/4.

The two-pair representations are proper before a is put back. At most one becomes improper because a is a negative point, by uniqueness of w=γ(u)+γ(v)−γ(c). In counting simple witnesses, discriminant roots discard at most four further representations. A repetition of a among the other positives permits at most one additional representation, since after fixing a twice the remaining one-positive, two-negative sum is proper and unique. Thus the positive degree at every nonexceptional point is q/4+O(√q). At any point its proper positive degree is at most (q+5+2√q)/4.

It follows already that the total number W of proper witnesses is at least (q−3)(q−7−2√q)/12: each nonexceptional positive slot contributes at least the lower bound minus one, and each proper witness has at most three distinct positive parameters.

## Counting negative appearances

Fix a negative parameter b, and let M=w+γ(b) have elementary symmetric coordinates A=M₁, D=(M₁²−M₂)/2, B=(M₁³−3M₁M₂+2M₃)/6. The monic cubic polynomial determined by the three moments M+γ(c) is
```
P_c(T)=(T−c)Q(T)−B,       Q(T)=T²−AT+D.
```
This identity follows by Newton's identities, including its constant coefficient. As b varies, B=e₃(w)+b e₂(w). These two coefficients cannot both vanish since w∉G. Hence at most one b has B=0. In that case P_c=(T−c)Q(T), so any three rational roots include c and the witness is improper.

For B≠0 the roots of P_c are the preimages of c under T↦T−B/Q(T). A cubic with three distinct rational roots gives six ordered pairs of distinct preimages. Put s=T₁−A/2, u=T₂−A/2, and d=D−A²/4. Off the diagonal and poles, equal images are equivalent to
```
(s²+d)(u²+d)+B(s+u)=0.
```
The discriminant in u is the polynomial
```
H(s)=−4d s⁴−4B s³−8d² s²−4dB s+B²−4d³.
```
It is not a square over the algebraic closure. For d=0 it has odd degree three. For d≠0 a square (a s²+b s+c)² would give a²=−4d, 2ab=−4B and c=da. The quadratic coefficient then requires b²=0, contradicting B≠0.

Thus |Σχ(H)|≤2√q+3. To see this, remove any square factors, which can alter at most two summands. The remaining nonsquare has degree at most four; the quadratic hyperbola identity or the genus-one Hasse bound, allowing at most two points at infinity, proves the estimate. If Q(T₁)=0, the affine equation is linear with exactly one solution instead of the two counted by 1+χ(H). Removing these poles, or excluding equal preimages, changes the count by O(1). There are at most four finite branch values since the derivative numerator is Q²+B Q′, a nonzero quartic. Aside from boundedly many pairs in such fibres, any ordered distinct preimage pair supplies the third distinct rational root, and each completely split fibre supplies six ordered pairs. Consequently the number of c giving a distinct rational triple is q/6+O(√q). For an upper bound including all repetitions it is at most (q+2√q+3)/6+4, by allocating the six pairs of every distinct split cubic and at most one cubic for each branch value.

For a simple witness additionally exclude c=b. A positive root equal to c is impossible for B≠0. A positive root equal to b would make w+γ(c) a two-term sum, so e₃(w)+c e₂(w)=0, excluding at most one c. Thus every nonexceptional negative site has simple negative degree q/6+O(√q), while all sites have proper negative degree at most (q+2√q+27)/6. [Hasse's theorem, §7.6](https://pub.math.leidenuniv.nl/~lenstrahw/PUBLICATIONS/Lingen/result.pdf#page=39)

## Deletion and disjoint witnesses

Each deletion destroys at most the sum of the positive and negative proper-degree upper bounds, namely (5q+10√q+69)/12. Comparing this with W proves the finite deletion inequality. An outsider cannot be added to the surviving subset. Every missing original curve point can be added, since G itself is B₃. This gives uniqueness of the maximal completion.

For the disjoint assertion, take the hypergraph whose edges are the supports of simple witnesses. The sign partition of a five-element support is unique: two choices would give equal doubled sums of the negative pair, and 2 is invertible and the curve is B₂. The codegree of every two parameters is at most four. If both are negative, the three positives are unique by B₃. If both are positive, the remaining one-positive, two-negative expression is proper and unique. If they have opposite signs, the remaining two-positive, one-negative expression is proper and unique for each of the two assignments. Removing the at most four exceptional vertices therefore costs at most sixteen edges at each retained vertex. The remaining simple 5-uniform hypergraph has degree (5/12)q+O(√q) at every vertex and maximum codegree four. The near-perfect matching theorem of Pippenger covers (1−o(1))q vertices. Its inputs and all constants above are uniform in w. [Pippenger's matching theorem, Theorem 1.1](https://web.math.princeton.edu/~nalon/PDFS/ayhyper2.pdf#page=2)

The independent [enumeration](moment_curve_five_witnesses.js) constructs every unordered moment triple and directly tests all negative pairs for each outsider. It checks unique signs, codegrees, and the finite lower witness count at eighteen field/outsider combinations through q=97. The [receipt](receipts/moment-curve-five-witnesses.json) includes the separate degree ranges and exceptional parameters.
