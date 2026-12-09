# Uniform determinant and Schur invariants; the remaining Gram obstruction

This is a continuation of `SPECTRAL_REDUCTION.md`. It proves several uniform algebraic invariants of the reduced matrix `C`, supplies an explicit non-diagonal Gram candidate and its exact Stein identity, and records one targeted exact trace audit. It does **not** establish a positive Gram certificate for all parameters or finish the zero-free conjecture.

Throughout, `1≤k≤min(m,n)`, `R=mn/k`, `D=k(k+1)/2`, and `N=k(k−1)/2`. The case `k=1` has an empty quotient. Statements concerning a Schur pivot below assume `k≥2`.

## 1. An exact symmetric determinant formula

Let `δ=det C`. The quotient reduction gives the exact leading gain

\[
 g=(-1)^{k-1}\frac{(m)_k(n)_k}{k!R^k}.
\]

The expansion of `ℓ(J−uI)⁻¹q` at infinity begins with `−g/u^k`. On the other hand,

\[
 F(Ru)=\frac{\det(I-uC)}{\det(I-uJ^{-1})}.
\]

Matching the leading coefficients proves

\[
 \delta=\frac{(m)_k(n)_k}{k!R^k\det J}>0.
\]

Using the diagonal entries of `J` from the reduction and grouping the poles by `a=j`, `b=k−i` gives the symmetric product

\[
 \boxed{
 \delta=
 \frac{\prod_{r=1}^{k-1}r!}{k^N}
 \prod_{a=1}^{k-2}
 \left[(1-a/m)(1-a/n)\right]^{-(k-a-1)}.
 }\tag{1}
\]

Empty products are one. In particular, `δ=1/2` for `k=2` at every admissible rectangle.

Here is a direct simplification of the product. The inverse poles are

\[
 \alpha_{a,b}=\frac{R(k-a-b)}{(m-a)(n-b)},
 \qquad a,b\ge0,\quad a+b<k.
\]

Their product has numerator `R^D∏_{r=1}^k r^(k−r+1)` and denominator
`∏_{a=0}^{k−1}(m−a)^(k−a)∏_{b=0}^{k−1}(n−b)^(k−b)`.
Multiplying by `(m)_k(n)_k/(k!R^k)` cancels one copy of every linear factor, leaving (1).

### Consequences for every admissible rectangle

For fixed `k`, `δ` decreases as either `m` or `n` increases; it decreases strictly in both variables for `k≥3`. Its largest value is at the square `m=n=k`. Its limit as both dimensions tend to infinity is

\[
 \delta_\infty=\prod_{r=1}^{k-1}(r/k)^{k-r}
 =\frac{\prod_{r=1}^{k-1}r!}{k^N}.
\]

This matches the difference-spectrum `r/k` with multiplicity `k−r` at that limit.

An alternative factorization proves a useful uniform upper bound:

\[
 \delta=\prod_{r=1}^{k-1}\prod_{j=0}^{r-1}
 \frac{R(r-j)}{(m-j)(n-k+r+1)}.
\]

For each factor,

\[
 \frac{R(r-j)}{(m-j)(n-k+r+1)}
 \le\frac{nr}{k(n-k+r+1)}
 \le\frac r{r+1}<1.
\]

The first inequality uses `m≥r`, and the second is equivalent to
`(k−r−1)(n−k)≥0`. Consequently

\[
 \boxed{0<\delta\le\frac{(k-1)!}{k^{k-1}}<1.}\tag{2}
\]

The first Schur reflection coefficient therefore has modulus strictly below one, and its pivot has the uniform positive lower bound

\[
 1-\delta^2\ge1-\left(\frac{(k-1)!}{k^{k-1}}\right)^2>0.
\]

This controls the product of all eigenvalues and the first Schur step; it does not control the largest eigenvalue modulus.

## 2. Coefficient bounds from the physical queue paths

The earlier exact queue representation also implies a useful polynomial structure. Retain only the states with positive population `(i,r)`, `1≤r≤i≤k`, and eliminate zero-population waiting intervals, which carry no cost. In accumulated-cost time, the holding rate at `(i,r)` is

\[
 \lambda_{i,r}=\frac{(m-i+r)(n-k+i)}r.
\]

Every discrete path is acyclic: either its stage increases or its population decreases within the current stage. It visits at least one state in each stage, hence between `k` and `D` states in total. The `m=k` final stage ends by deaths; it uses no spurious zero-rate holding factor.

Conditional on such a path `σ`, the holding-time factors are independent, and

\[
 F(Ru)=\sum_\sigma\pi_\sigma
       \prod_{v\in\sigma}(1-\alpha_vu)^{-1},
 \qquad\pi_\sigma\ge0,\quad\sum_\sigma\pi_\sigma=1,
\]

where `α_v=R/λ_v∈(0,1]`. Multiplying by the product over all `D` states gives the numerator

\[
 P(u)=\sum_\sigma\pi_\sigma\prod_{v\notin\sigma}(1-\alpha_vu).
\]

Because each omitted set has at most `N` elements, the monic characteristic polynomial

\[
 p(z)=\det(zI-C)=z^NP(1/z)
\]

is a positive mixture of monic degree-`N` polynomials whose roots belong to `[0,1]`: pad a smaller omitted set with zero roots. This statement is about the component polynomials; their mixture need not have all its roots in that interval.

Write

\[
 p(z)=\sum_{j=0}^N(-1)^je_jz^{N-j},\qquad e_0=1,
 \qquad e_N=\delta.
\]

For any `N` numbers in `[0,1]`, each product of `j` distinct numbers is at least the product of all `N`, and is at most one. Taking elementary symmetric sums and then averaging proves

\[
 \boxed{\delta\binom Nj\le e_j\le\binom Nj.}\tag{3}
\]

Since `0<δ<1`, the upper inequality is strict for `1≤j≤N`: equality would require every component's roots to be all one almost surely, forcing `δ=1`.

Let `p*(z)=z^Np(1/z)` and `a_N=(-1)^Nδ`. The first monic Schur transform is

\[
 q(z)=\frac{p(z)-a_Np^*(z)}{z(1-\delta^2)}.
\]

Its coefficients are

\[
 q(z)=\sum_{j=0}^{N-1}(-1)^j
 \frac{e_j-\delta e_{N-j}}{1-\delta^2}
 z^{N-1-j}.
\]

Equations (2) and (3) prove that all displayed unsigned coefficients are **strictly positive**. For `N≥2`, however, the next reflection coefficient

\[
 \frac{e_{N-1}-\delta e_1}{1-\delta^2}
\]

has not been shown uniformly to be less than one. That is already a concrete remaining condition on the recurrence's coefficients.

## 3. A non-diagonal Gram candidate with an exact rank-one Stein identity

For any real monic polynomial

\[
 p(z)=z^N+a_1z^{N-1}+\cdots+a_N,\qquad a_0=1,
\]

define upper triangular Toeplitz matrices, with indices `0≤i,j<N`, by

\[
 U_{ij}=a_{j-i},\quad V_{ij}=a_{N-j+i}\quad (j\ge i),
\]

and zero entries below the diagonal. Put

\[
 G=U^TU-V^TV.
\]

Let `M` be the companion matrix whose first row is `(-a_1,…,-a_N)` and whose subdiagonal is one. Then, with `v=G e_N`,

\[
 \boxed{G-M^TGM=vv^T.}\tag{4}
\]

This gives an explicit non-diagonal Gram candidate for the reduced characteristic polynomial. It does not require the original quotient `C` itself to be cyclic: `M` has the same characteristic roots.

**Proof of the identity.** For `e(x)=(x^(N−1),…,1)^T`, direct coefficient multiplication of the two Toeplitz products gives

\[
 e(x)^TGe(y)
 =\frac{p(x)p(y)-p^*(x)p^*(y)}{xy-1}.
\]

Also `Me(x)=xe(x)−p(x)e_1`, `G_11=1−a_N²`,

\[
 xe(x)^TGe_1=p(x)-a_Np^*(x),
 \qquad e(x)^TGe_N=p^*(x)-a_Np(x).
\]

Substituting these identities into `e(x)^T(G−M^TGM)e(y)` leaves

\[
 [p^*(x)-a_Np(x)]\,[p^*(y)-a_Np(y)]
 =e(x)^Tvv^Te(y).
\]

Equality of coefficients proves (4).

If `G` is positive definite, (4) implies that `M` is a contraction in the `G` norm, so every characteristic root has modulus at most one. Proving that definiteness uniformly for the matching polynomials remains open here. A positive semidefinite `G` alone is insufficient without controlling its kernel: reciprocal root pairs can lie in an uncontrolled nullspace. No such gap is silently discarded.

## 4. Why positive path mixtures do not finish this certificate

The polynomial

\[
 p(z)=\tfrac12\bigl[z^4+(z-1)^4\bigr]
 =z^4-2z^3+3z^2-2z+\tfrac12
\]

is a positive mixture of the exact kind in Section 2, with `δ=1/2`. Its first Schur transform is

\[
 z^3-\tfrac43z^2+2z-\tfrac43.
\]

The next reflection coefficient has modulus `4/3>1`. Its Gram matrix's second leading principal minor is `−7/16`, and the second power trace is `−2`. Thus it cannot have an entrywise nonnegative realization of its characteristic spectrum in dimension four.

Explicitly, its zeros satisfy `(z/(z−1))^4=−1`; one conjugate pair has squared modulus `1+1/\sqrt2>1`. This is **not a counterexample to Wästlund's recurrence**. It demonstrates that positive path weights, component roots in `[0,1]`, the coefficient bounds (3), and the uniformly positive first pivot do not by themselves prove the full disk. Any successful Gram or pair-state construction must use additional structure of the actual stage transition weights.

## 5. All power traces nonnegative would be sufficient

A nonnegative matrix realization would imply `Tr(C^r)≥0` for every positive integer `r`. The latter property alone, together with the known positive-real behavior of the transform, would already suffice.

Here is an elementary spectral argument. For a real finite matrix `C`, set `ρ=ρ(C)>0`. Suppose every `s_r=Tr(C^r)/ρ^r` is nonnegative. Then `0≤s_r≤N`. If `ρ` were not itself an eigenvalue, the Cesàro mean of `s_r` would tend to zero: every maximal-modulus eigenvalue has a nontrivial unit-circle phase, and every smaller-modulus contribution decays. Therefore the Cesàro mean of `s_r²` would tend to zero as well, since `s_r²≤Ns_r`.

But expanding `s_r²` as a sum over pairs of eigenvalues gives a positive limiting contribution for each maximal-modulus eigenvalue paired with its complex conjugate. Every other geometric phase average tends to zero. The matrix is real, so at least one such conjugate pair exists, including repeated real eigenvalues as appropriate. This is a contradiction. Hence `ρ` is a positive real eigenvalue.

For the matching numerator, `ρ>1` would therefore give a zero of `P(u)` at real `u=1/ρ∈(0,1)`. The denominator is strictly positive there and the probabilistic transform is finite and strictly positive, so this cannot occur. Thus

\[
 \boxed{\bigl[\forall r\ge1,\ \operatorname{Tr}(C^r)\ge0\bigr]
 \ \Longrightarrow\ \rho(C)\le1.}\tag{5}
\]

The premise has not been proved uniformly. This identifies a useful target weaker than constructing a specific nonnegative similarity and different from positivity of the matching cost's scalar cumulants. The latter controls the opposite inequality `Tr(C^r)≤Σ_v α_v^r` through the logarithm of the transform.

## 6. One targeted exact trace audit

`spectral_trace_series.py` computes the original triangular array in truncated rational power series, obtains the coefficients of `log F`, and uses

\[
 \operatorname{Tr}(C^r)=\sum_v\alpha_v^r-r[u^r]\log F(Ru).
\]

The independent quotient matrices in two already checked small cases are implementation guards, not a new parameter search. The substantive targeted audit is `k=m=n=20`, the square case known to have nontrivial complex numerator zeros. Its quotient dimension is `190`.

All twenty exact traces through order 20 are strictly positive. All twenty-one checked inequalities

\[
 [\operatorname{Tr}(C^r)]^p
 \le190^{p-1}\operatorname{Tr}(C^{rp}),
 \quad p\in\{2,3,4\},\quad rp\le20,
\]

also hold. These inequalities are necessary for a nonnegative `190×190` realization: for a nonnegative matrix `A=C^r`, closed walks give `Tr(A^p)≥Σ_i A_ii^p`, and convexity gives `Σ_i A_ii^p≥(Σ_i A_ii)^p/190^(p−1)`.

No obstruction appeared in this targeted audit. It proves neither the all-order premise in (5) nor the existence of a nonnegative pair-state matrix. The exact fractions and test scope are recorded in `spectral-traces-20.json`; no floating eigenvalue calculation is used.

## 7. A useful block identity for further basis work

The inverse bidiagonal blocks in the preceding reduction satisfy the closed formula

\[
 (U_i^{-1})_{j,l}
 =\frac{(-1)^{j-l}(m-l-1)_{j-l}}{i-j},\qquad j\ge l.
\]

With `W_i=diag((m)_j)` and the lower shift `S_i`, this gives

\[
 W_i^{-1}J_{ii}W_i
 =\operatorname{diag}\!\left(\frac{h_i(m-j)}{R(i-j)}\right)(I+S_i)^{-1}.
\]

Its inverse block is the positive bidiagonal matrix

\[
 (I+S_i)\operatorname{diag}(\alpha_{ij}),
\]

while `d_iW_i=(m)_i·((-1)^(i−j+1))_j`. This makes the local factorial/binomial basis explicit. It does not remove the inter-row coupling and terminal feedback, which are the remaining obstacles to a positive-cone or Gram argument.

## Verification and next obligation

The generic Gram identity was checked symbolically in dimensions one through four as a consistency check of the all-degree coefficient proof above. The determinant product was compared to the seven exact quotient matrices already recorded, without extending the parameter search. The positive-mixture obstruction was checked exactly.

The next substantive requirement is a uniform positive Gram decomposition, an actual nonnegative pair-state realization with a spectral bound, or an all-order proof of the trace premise in (5). None is supplied by these partial invariants. All material remains ordinary mathematical research and exact symbolic computation, with no new Lean check or full-target acceptance claim.
