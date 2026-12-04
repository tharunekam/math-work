# Sparse masks in mixed quartic boost sectors: a growing norm budget

Status: ordinary elementary proof, not Lean-verified. This is an actual discrete cross-distance bound for arbitrary sparse masks in the stated quartic regime, not a volume lower bound. It refines the deep-tail lemma of blob33b6757716660a9e5963d43daf499cdc5a55d7f4.

Let K/F be quadratic with F real quadratic, K of signature (2,1), one physical complex place and a pair of real embeddings +,-. Thus the physical squared absolute value of x is the physical embedding of N_{K/F}x, while its other F-embedding is x_+ x_-.

Let A,B be finite subsets of O_K, viewed in the plane by the physical embedding. Suppose both masks satisfy
\[
 |x_{\rm phys}|\le R,\qquad |x_+x_-|\le Y,
\]
and A contains a nonzero point. Put \(M=R^2Y\), necessarily at least 1 by integrality and the absolute norm of that nonzero point. There is an absolute numerical constant C such that
\[
 |\Delta(A,B)|\ \ge\
 \frac{|B|-C M(1+\log M)}{2}.
 \tag{1}
\]
By symmetry the larger size can be used if both masks contain nonzero points. The extension, discriminant, relative unit regulator, masks, and budgets may vary. For balanced sets of size n, if \(M=o(n/\log n)\), this gives at least \((1/2-o(1))n\) actual cross distances.

## 1. Two injective tails from an actual pin

Fix nonzero a in A. On any subset of B with \(|b_-|\le v\), the pinned distance is injective whenever
\[
 16R^2 v(Y+|a_+|v)<|a_-|.
 \tag{2}
\]
Indeed a collision b,b' implies equality in F of their squared norms from a. At the split place, writing delta=b-b', it gives
\[
 |a_-|\,|\delta_+|\le 2Y+2|a_+|v.
\]
For nonzero integral delta one also has
\[
 1\le |N_{K/\mathbb Q}\delta|
 =|\delta_{\rm phys}|^2|\delta_+\delta_-|
 \le 8R^2v|\delta_+|,
\]
contradicting (2). Swap the real coordinates for the other injective tail.

Take
\[
 v=\frac{|a_-|}{64M},\qquad w=\frac{|a_+|}{64M}.
\]
Since \(|a_+a_-|\le Y\), (2) and its transpose both hold. Thus all B-points with \(|b_-|\le v\) are distinguished by the pin a, and all with \(|b_+|\le w\) are separately distinguished. Their palettes may overlap, so only the larger tail count is guaranteed.

## 2. Uniform packing of the middle, with explicit logarithmic loss

In the remaining middle, both \(|b_-|>v\) and \(|b_+|>w\). The product budget gives
\[
 w<|b_+|<Y/v,\qquad
 \frac{Y/v}{w}=\frac{4096M^2Y}{|a_+a_-|}
 \le4096 M^3.
\]
The last inequality follows from the nonzero integer norm of a:
\(|a_+a_-|\ge1/|a_{\rm phys}|^2\ge1/R^2\).
Thus at most \(13+3\log_2 M\), rounded up if necessary, dyadic bins
\(X\le|b_+|<2X\) cover the middle.

Inside a bin scale the four real coordinates to
\[
 (\Re b_{\rm phys}/R,\ \Im b_{\rm phys}/R,\
   b_+/(2X),\ b_-/(Y/X)).
\]
They lie in [-1,1]^4. For two distinct points at sup distance at most eta in these coordinates, their nonzero integral difference would satisfy
\[
 1\le |N\delta|
 \le (2R^2\eta^2)(2X\eta)(Y\eta/X)
 =4M\eta^4.
\]
Take \(\eta=(8M)^{-1/4}\). Partitioning the bounded cube into subcubes of side at most eta gives at most
\[
 \left\lceil 2(8M)^{1/4}\right\rceil^4=O(M)
\]
points in the bin. This estimate has no hidden field constant and applies to both signs of the two real embeddings at once.

The middle therefore has \(O(M(1+\log M))\) points. Every remaining point lies in at least one injective tail, so the larger tail has at least half the remainder. This proves (1). A zero in B is harmless and belongs to both tail conditions.

## 3. Scope

The statement uses a common physical-radius bound and a common split-product bound for the masks; M bounds their product, not just the maximum individual absolute field norm when the two factors can vary independently. For common denominator D, scale all points by D and replace M by D^4M.

A candidate with a small complete palette in this mixed quartic setting must therefore have \(M\gtrsim n/(1+\log n)\), or fail the stated common-budget hypothesis. The lemma does not settle the critical regime \(M\asymp n/\log n\), nor does it apply a fixed-field asymptotic to a growing field.
