# Independent audit: fixed-field CM norm-element asymptotic

Reviewed candidate: 05ca655c7eb9a17b93ca1217eb34113353d024c4.
Reviewed final all-cardinality and half-product-disk sections: 4c42d851ddabca22d55d121e3eb9ea3792044efa.

Verdict: accepted as an ordinary fixed-field proof using the stated Hecke/Frobenian analytic inputs. No missing unit index or constant factor was found. This is not a Lean proof or a uniform estimate as the field varies.

## 1. Shape-character extension

Let N be the group of fractional ideal norms from K to F, P_N=N(P_K), and G=Cl_K/(1-c)Cl_K. The exact sequence P_N -> N -> G has finite quotient G.

For V=E_F cap N(K^*), an angular character on H/log V is well-defined on P_N by choosing a positive field-norm generator. Such a character extends to a unitary character of N: the circle group is divisible, so finite-index extensions admit the required roots. Pulling back through the ideal norm gives a character psi of I_K.

For a principal ideal (x), the character equals

\[
\exp\!\left(i\sum_{j=1}^d u_j\log|\tau_j(x)|^2\right),
\qquad \sum_j u_j=0.
\]

It annihilates units because N(E_K) is contained in V. This is precisely the principal-ideal compatibility condition for a Hecke character unramified at finite places. It is invariant under c.

If u is nonzero, weak approximation at the complex embeddings excludes the possibility that this infinity type agrees with any pure absolute-norm power. Thus the associated Hecke L-function has no displaced norm-character pole. Restricting the norm-ideal sum to P_N requires the finite-character orthogonality over G; every resulting twist still has the same nonzero infinity type.

The primewise Euler identity in the candidate is correct for these characters, including the inert norm q^2 and ramified norm q factors. The extra infinite product is absolutely convergent in Re(s)>1/2, and the remaining ramified factors are finite. The positive principal series has the stated positive coefficient.

Fixed-character nonprincipal contour estimates suffice for weak equidistribution. No estimate uniform over infinitely many angular frequencies is needed: approximate a bounded continuous torus function by a finite Fourier polynomial first, then take the counting limit.

## 2. Primary analytic theorem and coupon saving

Primary source with directly matching parameters:

M. D. Coleman, The Hooley–Huxley contour method for problems in number fields II: Factorization and Divisibility (2002), Theorem 1 and its proof, equations (2)–(4).
https://eprints.maths.manchester.ac.uk/297/1/HooleyHuxleyII.pdf

The theorem treats a bounded Frobenius multiplicative function theta(a), marking functions including the number omega of distinct prime divisors of prescribed Frobenius types, and the sums theta(a) z^omega(a), together with Hecke angular variables. Its singular exponent is the sum of the prime-class densities times the first-prime weights. The prime-power bounds hold here with absolute value at most 1. Finite ramified local factors can be restored separately.

For one split-prime coupon set S of density delta, the marked norm-ideal series is explicitly

\[
B(s,z)=B(s)\prod_{\mathfrak p\in S}
       \left(1+(z-1)(N\mathfrak p)^{-s}\right).
\]

Indeed the local factor at such a split prime is
1+z q^{-s}/(1-q^{-s}). Its singular exponent is therefore

\[
\alpha(z)=\frac12-\delta+\delta z.
\]

Taking any fixed number of z derivatives at zero leaves the exponent 1/2-delta and adds at most a fixed power of log log X. This gives the claimed exceptional-ideal bound for bounded coupon counts. The finite-union argument over the finitely many generators is valid.

Additional directly checked primary framework:

M. D. Coleman, The Hooley-Huxley contour method for problems in number fields III: Frobenian functions (2001), Theorem 1, its Hecke factorization (8), the contour treatment (12)–(15), and Note (i) for fixed-size intervals.
https://eprints.maths.manchester.ac.uk/299/1/HooleyHuxleyIII.pdf

Corollaries 2–3 discuss norm ranges and principal ideal norms. The positive-box element formula is derived in the candidate, not quoted as a statement of these corollaries.

The fixed-field setting is essential. A fixed exceptional zero lies strictly left of 1 and can be excluded by shrinking the fixed zero-free region. None of these arguments supplies uniformity as degree or discriminant grows.

## 3. Unit lattice, Jacobian, and tails

The Euclidean covolume of log E_F^+ in the sum-zero hyperplane is

\[
\sqrt d\,R_F [E_F:E_F^+]/2.
\]

The factor 1/2 is correct: the kernel of the absolute logarithm on E_F is {1,-1}, while its restriction to positive units is injective. Passing to V multiplies this covolume by [E_F^+:V].

The logarithmic coordinate Jacobian e^y/sqrt(d) and the identity

\[
\int_0^\infty e^{-w}\operatorname{vol}_H(S_w)\,dw=\sqrt d
\]

are correct. They give the candidate's regulator factor and, after the ambiguous-class formula, exactly the coefficient 2^(1-t), including the finite-unramified case.

For norm ratio x/X bounded away from zero, the translated-lattice counting function of the shape simplex is bounded and is discontinuous only on finitely many boundary hyperplanes in each compact region. Those boundaries have limiting Haar-times-Lebesgue measure zero, so the weak equidistribution applies.

An ideal of norm x has O_F((1+log(X/x))^(d-1)) positive generators in the box, uniformly in the lattice translate. Partial summation, rather than a global maximum of that weight, preserves a logarithmic saving in the exceptional-ideal estimate. Splitting at sqrt(X) gives a negligible low range; on the upper range the remaining integral is bounded by

\[
X\int_0^\infty e^{-u}(1+u)^{d-2}\,du
\]

for d>=2. The case d=1 is unweighted. The same argument makes the x/X -> 0 tail uniformly negligible after taking the counting limit. No unit-coset factor is lost.

## 4. Complete half-product disks

Let Lambda be the Minkowski lattice of O_K in C^d, with Euclidean covering radius rho. Define

\[
P_R=\{x\in O_K:|\tau_jx|\le R\ \text{for all }j\},
\quad
A_R=\{x\in P_R:\operatorname{Im}\tau_1x>0\},
\quad B_R=-A_R.
\]

These sets are exactly balanced and disjoint.

If a representative w satisfies all |tau_j w| <= 2(R-rho) and Im(tau_1 w)>2rho, choose a lattice point a within rho of w/2 and set b=a-w. The coordinate error is at most rho, so a,b lie in P_R; their first imaginary parts have opposite signs. Thus w=a-b is a cross difference. Negative imaginary parts are handled by replacing w with -w without changing its norm.

Represented norm elements not obtained this way can be injected, by choosing one representative each, into the slab

\[
|\operatorname{Im}\tau_1w|\le2\rho,\qquad
|\tau_jw|\le2R.
\]

Attach disjoint bounded fundamental cells to its lattice points. Their union lies in a fixed-thickness enlarged slab with all other dimensions O(R), giving O_K(R^(2d-1)) points. This argument needs no rationality property of the separating hyperplane.

Consequently

\[
\mathcal N_{K/F}(4(R-\rho)^2)-O_K(R^{2d-1})
\le |\Delta(A_R,B_R)|
\le \mathcal N_{K/F}(4R^2).
\]

The slab error is negligible relative to R^(2d)/sqrt(log R). The exact cross-palette asymptotic claimed for this particular balanced family follows.

The final note also correctly repairs the earlier subsequence-only construction criterion: for each fixed field and eta>0, choose a radius with asymptotic lattice count 2(1+eta)n, retain exactly 2n points, and partition them into two sets of size n. Deleting points preserves the cross-palette upper bound, so the construction applies to every sufficiently large n.

## Scope

The proof and the coefficient are accepted for each fixed maximal CM order and the stated complete windows. The review does not justify growing-field uniformity, a preasymptotic estimate at fixed house radius, or a lower bound for arbitrary sparse subsets or partitions.
