# Fixed-excess allocation and its operator boundaries

This checkpoint adds a simultaneous marked-loss payment theorem for every fixed excess bound, an exact small-prime obstruction to extending the same paired-split family without a threshold, and a complete-prime-power kernel formulation with two proved operator obstructions. The positive allocation includes every marked partition in its stated class, including sources with only one one. It does not prove nonnegativity of a complete coefficient at all indices.

The base is `tharunekam/open-math-agents`, w03 commit `a12069a9452fec608c312eb3c71f0ea49dca515c`, with the existing 616-entry run manifest. All new sources and reviews below are ordinary mathematics and exact arithmetic. No new Lean result, coefficient range, fixed-gap infinitude, or historical novelty is claimed.

## 1. Fixed excess: simultaneous payment, including the complete fixed-gap loss

Keep the actual normalization

\[
e_n=\frac1{D_n}\sum_{d\mid n\Pi_n}\frac{[x^n]H_d}{d},
\qquad D_n=\prod_{\ell\le n}(1+1/\ell),
\]

and write `h_n` for its squarefree part with the same normalizer. The full marked-one sum is `W_N`; it includes the prime-two factor. For balanced odd primes `p<q<2p`, set `k=q-p` and `N=k+1`. The exact previously established identity is

\[
e_{pq}=h_{pq}+\frac{e_q}{p(p+1)}+\frac{e_p}{q(q+1)}
-\frac{W_N}{(p+1)^2}.
\tag{1}
\]

For every fixed integer `D>=1`, the new proof gives an explicit finite threshold `P_D` and a disjoint squarefree reservoir `R_D(p,q)` for every eligible pair `P_D<=p<q<2p`. It pays simultaneously the complete length-two marked component and every marked component of excess `N-s<=D`:

\[
R_D(p,q)-\frac{\mathcal W_D(N)}{(p+1)^2}>0,
\quad
\mathcal W_D(N)=W_{2,N}
+\sum_{\substack{s\ge4\ {\rm even}\\N-s\le D}}W_{s,N}.
\tag{2}
\]

The length-two component is covered for every balanced pair, without this threshold. For higher lengths, a source `mu` is lifted to `(p^2,p*(mu-{1}))`. Its only surviving extra power branch is at `p^2`. Positive sources receive paired-split donors chosen by a congruence rule; negative sources already satisfy the signed reservoir comparison and have positive actual lifts. The rule also handles the case of exactly one one.

A finite Euler-product bound supplies enough admissible parameters uniformly over source profiles and prime pairs for each fixed `D`, including nonunit congruence classes. Exact multiplicity factors and recovery from the two non-`p` parts prevent reuse across source profiles. The donors have gcd one, so their higher-power branches vanish by proof; all cutoff-prime normalizers remain present. The resulting actual corrected block is positive as a separate statement. It is not an extra term to add to (1).

For each fixed even gap `k>=2`, choosing `D=max(1,k-3)` covers every marked even length. Consequently, for every sufficiently large eligible prime pair of that gap,

\[
R_D(p,p+k)-\frac{W_{k+1}}{(p+1)^2}>0.
\tag{3}
\]

The threshold is effective and very large. The theorem neither asserts infinitely many pairs of a prescribed gap nor supplies one fixed threshold for all growing gaps. Its independent review covers the symbolic prime supply, local signs, multiplicities, injectivity, signed budget, and the two prescribed local fixtures; it does not infer the theorem from those fixtures.

[Fixed-excess proof](nonnegativity/sign-recurrence-review/fixed-excess-power-allocation/FIXED_EXCESS_POWER_ALLOCATION.md) · [Independent noncontributor review](nonnegativity/sign-recurrence-review/fixed-excess-power-allocation/independent_review/COORDINATOR_FIXED_EXCESS_REVIEW.md)

## 2. A complete small paired-split family that cannot pay its source

The separate collision-aware rule permits every distinct part value `b` after removing one one, and every canonical split `1<=a<p/2`. If `h_a,h_(p-a)` count retained reduced parts, its exact denominator ratio includes

\[
\frac{pm}{b\,a^2(p-a)^2(h_a+1)(h_{p-a}+1)}.
\]

The general sign criterion allows an even number of local sign reversals; positivity is not restricted to the earlier sufficient congruence rule. Recovery remains injective with retained duplicate parts.

At the single prescribed pair `p=7,q=13`, take `mu=(1,1,2,3)`. Its lift is `(49,21,14,7)` of degree 91. The complete family has nine distinct donors, from `b=1,2,3` and `a=1,2,3`. Even the maximum over all donor subsets, obtained by taking all three positive donors, leaves

\[
w_{91}(\lambda)+\sum_{\text{positive donors}}w_{91}(\rho)
=-\frac{75989}{11616998400}<0.
\tag{4}
\]

The stronger squarefree reservoir-minus-designated-loss comparison is `-127439/11616998400`; the two deficits differ by exactly `L/p^2`. All 24 cutoff primes and required powers are retained in the literal arithmetic.

This is an obstruction to sourcewise payment by this precise finite paired-split family at every balanced pair. It does not contradict the eventual fixed-excess theorem, compute `e_91`, or exclude a larger donor family or payment between sources. Root's pre-freeze scalar contribution is disclosed; its later replay remains contributor-scoped. A separate noncontributor review approves the whole collision statement and exact maximum.

[Collision-aware proof](nonnegativity/sign-recurrence-review/collision-aware-power-splits/COLLISION_AWARE_SPLIT_OBSTRUCTION.md) · [Independent noncontributor review](nonnegativity/sign-recurrence-review/collision-aware-power-splits/independent_review/COORDINATOR_COLLISION_REVIEW.md)

## 3. A completed kernel, with proved limits on stronger positivity routes

For squarefree `d`, let `R_d=C_d^(mu(d))` and `G_d=R_d^(1/2)-R_d^(-1/2)`, using the constant-one formal powers. The new kernel `Gamma_(i,j)` averages products of coefficients of `G_d` and sums all common-index dilations, retaining each forced-prime probability. Its finite-cutoff definition is consistent, and the completed kernel is positive semidefinite. It satisfies the exact actual-modulus identity

\[
\boxed{e_n=\frac12\sum_{i=1}^{n-1}\Gamma_{i,n-i}.}
\tag{5}
\]

This includes every even logarithmic order and every contributing prime power. The construction does not replace `n*Pi_n` by an incomplete or enlarged fixed modulus. Positive semidefiniteness does not imply entrywise or anti-diagonal nonnegativity.

The packet proves three concrete further statements:

- Every even target has an explicitly positive diagonal component `Gamma_(m,m)`. The remaining off-diagonal terms still need a signed budget; the diagonal is not by itself a lower bound on `e_(2m)`.
- The actual even-length Frobenius characteristic in this model fails Schur positivity for **every integer `n>=3`**. At even indices an equal-part moment exceeds the identity value; at odd indices the identity value is zero while an included two-part value is positive. The separate degree-four calculation shows a Schur-positive squarefree input leaving that cone under actual power completion, while `e_4=1/3` stays positive.
- For the completed odd-prime kernel `A_(i,j)`, no constant `c>0` makes `(A_(2i,2j)) >= c*(A_(i,j))` in positive-semidefinite matrix order. A two-dimensional test vector gives original quadratic value one and doubled value zero. This does not disprove the weaker entrywise quarter condition.

One predeclared entry, `Gamma_(4,102)`, is positive despite its negative power correction. Root's distinct 32-core replay retains all 27 primes through 106 and matches the author's exact value. This single entry is not a coefficient range or a proof of any general kernel inequality.

[Completed-kernel proof](nonnegativity/complete-mean-operator/FULL_POWER_HALF_KERNEL_AND_CONE_OBSTRUCTIONS.md) · [All-index Schur addendum](nonnegativity/complete-mean-operator/schur-family-addendum/ALL_INDEX_SCHUR_OBSTRUCTION.md) · [Root independent review and replay binding](nonnegativity/complete-mean-operator/independent_review/ROOT_COMPLETE_OPERATOR_REVIEW.md)

## 4. Exact remaining obligation

For the fixed-gap regime covered by (3), equation (1) becomes

\[
e_{pq}=(h_{pq}-R_D)
+\left(R_D-\frac{W_{k+1}}{(p+1)^2}\right)
+\frac{e_q}{p(p+1)}+\frac{e_p}{q(q+1)}.
\tag{6}
\]

Only the parenthesized reservoir-minus-loss term is proved positive by the allocation. To finish the sign through this decomposition, the other three terms must be bounded below by the negative of that proved remainder. Their general signs are not established by this checkpoint. Adding the separately positive actual block to (6) would reuse matching terms already present in `e_q`.

For all target indices, the completed-kernel formulation requires the anti-diagonal sum in (5) to be nonnegative. Entrywise nonnegativity would suffice, but is unproved here; the Schur-cone and positive matrix-order routes just described are unavailable. These are limits on particular proof mechanisms, not negative complete-coefficient examples.

The previously reviewed catalogue bridge multiplies `e_n` by the positive factor `n*prod_(ell<=n)(ell+1)` for every catalogue prime `Q>n`. Thus these are statements about the prescribed target normalization. Full nonnegativity is not proved by this work.

## 5. Frozen source and review identities

| Packet | Source SHA256 | Whole-statement review JSON SHA256 |
| --- | --- | --- |
| Fixed-excess allocation | `75f386ca801e965fff764314a29a01d60490639bb8924656c0a431d7725cba77` | `78d5b6d38fc8d152f1862e2c662e4496f05baa5b97e71d660e4b1356cfed4e0e` |
| Collision-aware obstruction | `d68d676eab175b26871988a3470914dece26197be3484f27317aa7c5788070ab` | `e2245e1046a6c1bd34dd9a6b0ba8a038a1f2286423fbc1481b493eff284c3d03` |
| Completed kernel | `312ee420cd7d764c90e5c802d8c48b5c3a90d5d17e41ccb43a1ebdf370f9510e` | `96dba0c34b002db7a1d5992e9f2faf4eb0dbed6c9dc6858e2b7d069bc1b16bc0` |
| All-index Schur addendum | `bc77b534b2d321ae9fdc330f3ab459600c9efe7b632b2ccf0175399c7f6ff09f` | Included in the same root review above |

The source payload preserves the exact frozen UTF-8 bytes and Git blob identities. Previously published input snapshots are referenced and hash-checked rather than duplicated. Only new research, exact certificates, and scoped reviews are included. Root owns the subsequent repository publication, STATE, and run-manifest updates.
