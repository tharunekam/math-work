# Polynomial obstruction for arbitrary non-affine-edge graph lifts

This extends the previous affine-edge degree barrier to **arbitrary symmetric graph assignments** of bounded Boolean degree, using the common-diagonal coefficient method. It is an analytic research obstruction, not a root solution or a claim of external originality. The coefficient/zero-count method is related to Cohen–Tal, *Two Structural Results for Low Degree Polynomials and Applications*, arXiv:1404.0654, particularly their polynomial-on-a-subspace argument. The extra requirement here is a single subspace H with both endpoint variables in H; an arbitrary constant subspace of V×V does not ensure this.

## 1. Normalize by a vertex switch

Let V=F₂^m and g:V×V→F₂ be any symmetric graph label with g(x,x)=0. Set q(x,y)=g(x,y)+g(0,x)+g(0,y). Then q is symmetric, q(x,x)=q(x,0)=0, and has the same triangle parities as g. Let D≥2 be an upper bound for the total squarefree Boolean polynomial degree of q (not an assumption that g is affine in either endpoint). This degree is invariant under invertible simultaneous linear coordinate changes.

Call H≤V a zero square if q is identically zero on H×H. The zero subspace is one. On every zero square all graph triangle parities are zero.

## 2. Exact coefficient-budget extension theorem

For h≥0 define
```
B_D(h) =
  sum_{I,J ⊆ [h], J ≠ ∅, |I|+|J| ≤ D−1} (D−|I|−|J|)
+ sum_{I<J, |I|+|J| ≤ D−2} (D−|I|−|J|),
```
where the second sum is over distinct unordered pairs of subsets, using any total order. If H is a zero square of dimension h, it extends to a strictly larger zero square whenever m−h>B_D(h). More quantitatively, in any complement Z there are at least 2^(m−h−B_D(h)) vectors z (including 0) for which H+⟨z⟩ is a zero square, when B_D(h)≤m−h. The bound can be improved by summing the actual degrees of the nonzero coefficient polynomials below. Distinct nonzero z in a fixed complement yield distinct extensions.

**Proof.** Write a,b∈F₂^h for the coordinates of vectors in H, identified with their images in V. For z∈Z form
```
P(a,b,z) = q(a+z,b)+q(a,b)
R(a,b,z) = q(a+z,b+z)+q(a+z,b)+q(a,b+z)+q(a,b).
```
Since q|H²=0, all four types of edges in (H+⟨z⟩)² vanish exactly when P and R vanish identically in a,b: P treats one shifted endpoint, symmetry treats the other, and R treats both once the first two are zero.

Expand P,R uniquely in squarefree monomials a_I b_J. The coefficient of a_I b_J has degree at most D−|I|−|J| in z. This follows from linear substitution preserving total degree and reducing repeated Boolean variables using x²=x. In P every surviving term involves at least one z from the first endpoint; hence |I|+|J|≤D−1. Also P(a,0,z)=0, so J≠∅. In R, inclusion-exclusion cancels every term lacking a z selected in the first endpoint or a z selected in the second endpoint. Thus surviving terms have |I|+|J|≤D−2, even if their two z factors reduce to one. R is symmetric in a,b, and R(a,a,z)=0 by q(x,x)=0 and symmetry. Consequently its coefficients satisfy c_{I,J}=c_{J,I}, c_{I,I}=0: substitute b=a, cancel off-diagonal terms in pairs, and use independence of the monomials a_I. Thus only I<J need be checked. Every retained coefficient vanishes at z=0.

Let c_1,...,c_l be the retained coefficient functions and F(z)=∏(1+c_i(z)). This is the indicator of the desired extensions, is 1 at zero, and has degree at most B_D(h). A Boolean polynomial in n variables of degree <n has even support, since each monomial omits a coordinate and hence contributes an even sum. Therefore if m−h>B_D(h), the support contains a nonzero z. More quantitatively any nonzero Boolean polynomial of degree b has support at least 2^(n−b): induct on n using f=A+x_n C; if C≠0, at least one of the two evaluations is 1 whenever C=1, and deg C≤b−1. If C=0, the support doubles. Apply this to F. The argument using actual degree sums is identical. QED.

For D=2 the budget is exactly h (the usual alternating bilinear isotropic-subspace extension). For D=3 it is h²+binom(h,2)+4h. For fixed D it is O_D((h+1)^(D−1)). The theorem is about total degree of the switched graph, not degree of the direction-affine function ℓ.

## 3. Consequence for the old template

Suppose the old translation-invariant triple template t on V has no internally compatible k-set, k≥4, and g suppresses every diagonal overlap triple (at all anchors). The exact 3+3 criterion in the previous anchor-suppression notes says a diagonal split is compatible precisely when all four graph triangle parities on the associated affine plane equal its old direction sign. This criterion applies to arbitrary g, not just affine-edge graphs.

For any zero square H, every affine 2-plane contained in H has all graph triangle parities zero. Complete suppression therefore forces t(L)=1 for every 2-dimensional L≤H. The old template restricted to H is the constant-one triple coloring, hence compatible (four triangle signs on every tetrahedron sum to zero). Thus |H|≤k−1.

Taking H maximal by inclusion, write L=floor(log₂(k−1)). The extension theorem gives
```
m ≤ h+B_D(h) ≤ L+B_D(L).
```
In particular, for fixed D, m=O_D((log k)^(D−1)); this rules out the desired m/k² unbounded subsequence for every fixed-degree graph, even genuinely non-affine-edge graphs. It is a distinct restriction from the prior affine-edge theorem (which can be stronger for growing degree).

There is also a growing-degree consequence. For any fixed ε>0 and D≤(1−ε)L, use B_D(L)≤2D Σ_{i=0}^{D−1} binom(2L,i). The binomial entropy bound gives B_D(L)≤2D·2^(2L H₂((1−ε)/2)), where H₂(p)=−p log₂p−(1−p)log₂(1−p)<1. Hence m/k² tends to zero for k→∞. A full-suppression construction achieving an unbounded ratio must eventually escape every such degree bound along its successful subsequence. No conclusion is asserted for unrestricted-degree graphs.

## 4. Partial suppression

Even without complete suppression, if H is a zero square with s≥k, every k-subset of H contains an old t=0 triple: otherwise all its triples are 1 and it is compatible. Every 2-direction in H appears as the direction of exactly s distinct triples in H (four per affine plane). Counting k-subsets containing a t=0 triple gives at least ceil((s−1)(s−2)/(k(k−1)(k−2))) such directions. Every affine plane inside H of each such direction supports the compatible diagonal 3+3 split. Hence each contributes s/4 surviving anchored planes inside H. This only bounds the supply of small mixed splits, not the size of the largest compatible split. The earlier obstruction for affine-edge graphs did not cover arbitrary polynomial dependence on both endpoints.

## 5. Verification

The finite audit independently generates symmetric diagonal-zero normalized ANF graph polynomials with old H×H zero. It evaluates every pair in each proposed extension, computes P,R by four-value differences, recovers their coefficients by Möbius transforms in H coordinates and then in complement coordinates, checks all forbidden support and degree bounds, and checks the exact extension equivalence, parity and support inequalities. It includes exhaustive small bilinear cases and targeted higher-degree cases. No finite audit proves the asymptotic theorem; the proof above does.

Audit output: {"graphs":377,"coefficientChecks":16840,"pointChecks":38020,"strictBudgetCases":155,"extensionPoints":19268,"positiveSupportChecks":215,"nonlinearGraphs":231,"exhaustiveBilinear":74}.

The companion Lean candidate is a standalone, recursive Boolean cube parity proof for polynomials missing a full-support monomial, plus graph-switch and two-coset identities. It does not yet formalize the polynomial coefficient bookkeeping, rank, or exact root. Local Lean unavailable; pinned hosted verification pending. No upstream filing, novelty claim, or READY_FOR_PUBLISH status.
