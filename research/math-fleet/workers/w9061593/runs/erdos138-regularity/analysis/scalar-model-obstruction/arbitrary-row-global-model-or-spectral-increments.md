# Global scalar agreement or a positive family of physically incrementing rows

Let n≥1, let p≥5 be prime, and let S⊂F_p^n have normalized density at least d>0. Suppose g:S→F_p is sixth-Freiman on each of its genuine nonempty coordinate fibers. For i=1,…,n, write S_(i,u) for the original one-dimensional fiber at the other n−1 coordinates u, let δ_(i,u)=|S_(i,u)|/p, and call the row bad if no scalar affine formula agrees with g on its entire original domain. Treat empty rows as good. Define
\[
  E_i=\mathbb E_u\sum_{\chi\ne0}|\widehat {1_{S_{i,u}}}(\chi)|^8 .
\]
Use normalized Fourier coefficients on F_p and uniform probability on the p^{n−1} contexts.

When p is at least originalAnchorThreshold(d/2,n), at least one of the following assertions holds.

1. There are a polynomial P over F_p of individual degree at most one in each of the n variables and a subset T⊂S of density at least trueAnchorDensity(d/2,n)>0 on which the actual equality P(x)=g(x) holds.
2. We have Σ_i E_i ≥ d^8/(768 n^7). Moreover, for some single coordinate i, a proportion at least d/(4n) of all its original contexts are bad and have δ_(i,u)≥d/(4n). Each such row has an actual nontrivial coefficient β≥(δ_(i,u)^7/(3(1−δ_(i,u))))^(1/6). There is an arithmetic progression in this original row of length at least floor(p/Q) on which its mark density increases by at least 7β/16, with, for example, Q=ceiling(16πδ_(i,u)/β). The coordinate i is common; the characters and progressions may vary with u.

## Proof

Let V consist of the sites of S that lie on good rows in every coordinate. If |V|≥(d/2)p^n, every occupied coordinate row is scalar affine on its actual V-marks: take the affine formula for its original S-row and restrict it. The theorem positive_local_model_of_row_affinity applies directly to V with the prime coordinate chart and d/2. Its anchor construction yields the first alternative. No closure of V under coordinate replacement is assumed.

Otherwise the removed fraction exceeds d/2. Put X_(i,u)=δ_(i,u) on bad rows, and zero elsewhere. Every removed original site lies on some bad row, hence by the union bound Σ_i E_u X_(i,u)>d/2. At each bad row the original four-difference support estimate in nonaffine-rows-force-original-support-increments.md gives an eighth-moment contribution at least X_(i,u)^8/3. On good rows the same lower bound is zero. Apply Jensen to t↦t^8 over the uniform probability space of the n coordinates and their genuine contexts. This gives
\[
 \sum_i E_i \;\ge\; (n/3) \left(n^{-1}\sum_i\mathbb E_u X_{i,u}\right)^8
 \;>\;d^8/(3\cdot 2^8 n^7).
\]
One coordinate i satisfies E_u X_(i,u)>d/(2n). Since 0≤X≤1, the probability of X≥d/(4n) is at least d/(4n). Here X>0 means a genuinely bad nonempty row. Apply the proved row support estimate and finite-arc increment independently to every member of this positive family. For a fixed lower density the integer Q has a uniform upper bound depending only on d and n; thus, once p is sufficiently large, the progression occupies a uniform positive fraction of each true physical row.

## Consequence for the higher reduction

No bounded catalogue of domains, uniform lower bound on every occupied row, or tensor-product assumption is present. The previous countermodel places a real obstacle on the second branch: a nontrivial physical frequency can vary with the original row. The remaining issue is to use or align the resulting marks across contexts to obtain a registered original density increment. An increment in a row of the selector domain is an assertion about that domain. Transport to the original balanced function in the registered reduction requires a further argument.
