# Positive power-rough, squarefree, mutually coprime near-square competitors
2026-12-08 — independent W47 paper theorem. No primality or kernel verdict. Uses the preceding near-power-roughness-bv.md (d66c66206cf5199140d9935c6d2af06c20fcfe33), which supplies the refined diagonal/off-diagonal moment bound, and the earlier Haar positivity theorem (b932d3b5f1fd36287ae9bb9f4565a4df2720affa). Replaces the first proof's fixed Bonferroni truncation with the fundamental lemma, so the new cutoff can be substantially larger.

## Theorem
Write L=log X. Let h=h(X) tend to infinity arbitrarily slowly, subject only to h=o(L/log L), and let omega(X) tend to infinity. For all but o(1) of primes m in (X,2X], and all but o(1) of their distinct eligible offsets u=F_i+F_j²<=2m, each supplied representation admits at least h²/omega(X) distinct competing residuals r=m²+u-F_s-F_t², different from m², within the strict adjacent-square interval, meeting all original index and parity conditions, and each having all prime factors >X^(1/h). Moreover they can all be taken squarefree and pairwise coprime; distinct displacements across the entire retained source-target dictionary share no such prime factor. In particular Omega(r)<=3h for large X.

Fixed-power consequence: for every epsilon>0 there exists a finite H=H(epsilon) such that, for all sufficiently large X, at least 1-epsilon of the prime roots, and at least 1-epsilon of the eligible distinct offsets on each retained root, have at least one positive odd squarefree competing residual with at most 3H prime factors and least prime factor >X^(1/H). One can also require any fixed number of pairwise coprime competing residuals by increasing H. No assertion that H can be taken as 1,2, or another small absolute number.

## 1. Relative transfer of mixed moments by the beta sieve
Retain the full rectangle, baseline cylinder, normalized weights G_Y(V), W_Y and independent root-unit model in near-power-roughness-bv.md. Take Z=X^(1/h), D=X^(1/4). For fixed candidates V,V' and cutoffs Y1,Y2<=Z, let B_q be the forbidden union, beta_q=|B_q|/(q-1)<=4/(q-1) for q>y0, and beta_q=0 for smaller q. Baseline y0 is a sufficiently large absolute constant. Extend beta multiplicatively to squarefree integers. The survival model probability P=product_(q<=Z)(1-beta_q) is positive. The local density bound and Mertens give a fixed uniform sieve dimension 4 bound
 product_(w<=q<=z)(1-beta_q)^-1 <= C(log z/log w)^4
 for 2<=w<=z. This follows also from comparing each factor with (1-1/q)^-4 up to O(1/q²); constants independent of V,V',u and cutoffs.

Apply the standard combinatorial fundamental lemma of sieve theory (e.g. Tao's 254A Notes 4, Lemma 17 and the combinatorial coefficients preceding it) to this union of residue exclusions, at level D and s=log D/log Z=h/4. It gives upper and lower inclusion-exclusion weights lambda_d^± of absolute value <=1, supported on squarefree d<=D with primes <=Z, sandwiching the survival indicator, and both model weighted sums equal P(1+O(exp(-s))) with uniform constants. The statement with O(exp(-s)) suffices; for h sufficiently large, the constants can absorb the baseline choice. This is a relative model error, not an absolute error subsequently multiplied by a large normalization.

For actual primes m in (X,2X], the excluded intersection for d is a union of at most 4^omega(d) reduced classes. Let E_X(d) be the absolute maximal class error relative to uniform units among these primes, as defined in the preceding note. BV gives sum_(d<=D) E_X(d) <<_A X/L^A for every fixed A (P_X normalization as before). For d<=D, the trivial residue count yields E_X(d)<=C X/phi(d). For the squarefree support, the weighted error is controlled uniformly by Cauchy–Schwarz:
 sum_(d<=D,squarefree) 4^omega(d) E_X(d)
 <= (sum E_X(d))^(1/2) (sum_(d<=D,squarefree) 16^omega(d) E_X(d))^(1/2)
 <<_A X L^(-A/2+8).
The last estimate uses
 sum_(d<=D,squarefree)16^omega(d)/phi(d)
 <= product_(p<=D)(1+16/(p-1)) << L^16
 by Mertens. Arbitrary BV log savings absorb this fixed loss. Divide by P_X~X/L to obtain O(L^-M) for any fixed M. Consequently the actual survival probability is P(1+O(exp(-h/4)))+O(L^-M), uniformly for all selected pairs and cutoffs; the same holds for a single candidate. Multiplying by the deterministic reciprocals defining G changes the additive error by at most C(log(2Z))^4<=C L^4, while the relative error remains proportional to the corresponding independent expected product.

The refined collision and diagonal argument in the preceding note works for this general Z: for fixed R the small primes through T=L³ contribute C R^-1/4+O((log L)^5/L); the large off-diagonal collision primes contribute O(L^-2(log L)^3), since each divides the nonzero integer V-V'; the diagonal increment telescopes and contributes C(log(2Z))²/N=O(h^-2+L^-2), with N~cL². Therefore E_ind W_Y² is bounded uniformly for every Y<=Z (use the same estimate from the baseline), and by Cauchy–Schwarz E_ind W_Y W_Y' is uniformly bounded. Averaging the preceding relative and additive survival errors over all candidate pairs gives
 |E_prime(W_Y W_Y')-E_ind(W_Y W_Y')| << exp(-h/4)+L^-M
 uniformly for Y,Y'<=Z, with any fixed M after adjusting BV. In particular
 E_prime[(W_Z-W_R)²] <= C R^-1/4+O((log L)^5/L+h^-2+exp(-h/4)).
This relative-error averaging is essential; bounding every normalized pair by its worst-case maximum before multiplying the fundamental-lemma error would lose the slowly growing h range.

## 2. Positivity and count
When h(X)→∞, the same fixed-R convergence and compactness argument as the preceding note proves uniformly over supplied i,j that W_Z>b_X for all but o(1) of prime roots for every b_X→0. Strict positivity of each profinite Haar W_infinity is the only inherited nontrivial existence input. The count is at least N W_Z/[C(log(2Z))²] >= c h² W_Z, since h=o(L/log L). The at-most-one central candidate is dropped using a slower diverging auxiliary loss if needed. Uniform averaging over all original index pairs gives the stated two-level almost-all count.

For fixed h=H, take the iterated limit H→∞ after the limsup X→∞. The same compactness proof gives
 lim_(H→∞) limsup_(X→∞) sup_(i,j) P_prime(W_Z<=b)=0
 in the further limit b↓0 (more precisely, for every eta>0 there is b>0 and H0 so that the limsup is <=eta for every H>=H0). To justify this order, if not, choose b_k↓0, H_k→∞ and X_k→∞ from the contrary limsups; then the displayed moment bound with h=H_k and fixed R and the compactness argument give convergence along a subsequence to a strictly positive Haar variable, contradiction. Thus for a chosen small loss probability and positive b, take H sufficiently large that c H² b exceeds any prescribed fixed count plus one. Apply the same averaging and Markov to get the epsilon conclusion; constants in the pair box versus distinct-offset count are absolute. The factor bound is Omega(r)<=log(4X²+O(X))/log Z<=3h for large X, independently of h.

## 3. Squarefreeness and privacy on the entire retained dictionary
Discard the original offsets u>X exp(-sqrt(L)); by exponential Fibonacci growth these lie in the union of two boundary strips of width O(sqrt(L)) in the O(L)-by-O(L) original index box. They account for only O(L^(3/2)) pairs and hence distinct offsets, negligible against the uniform lower bound cL². Competing V in the fixed rectangle are O(X^(5/6)). Thus every nonzero signed displacement d=u-V in the retained dictionary has |d|<=B=2X exp(-sqrt(L))<X for large X, and there are O(L^4) such integers (irrespective of actual root).

Use the exact elementary large-square-divisor estimate in sparse-displacement-20261208/UNIFORM-ROUGH-SQUAREFREE-PARTS.md (7540596027540308b94d73111b4c255437cfa6cb), with Y=floor Z, Q=floor sqrt(BX), K=floor((4X²+B)/Q²). Here Y<Q<X eventually, and
 K=O(X/B), Q=O(sqrt(BX)), B sqrt K=O(sqrt(BX)).
Hence the exceptional root count for all d is
 O(L^4 (X/Z + sqrt(BX) + X/B)).
Since h=o(L/log L), Z exceeds every fixed power of L for large X, and the bound is o(X/L^A) for every fixed A. The same is true for each sufficiently large fixed H. All noncentral rough residuals in the retained dictionary are therefore squarefree, simultaneously. This step does not presume roughness of other dictionary members.

For distinct d,e, any common prime q>Z divides d-e, with |d-e|<=2B<X. There are at most log(2B)/log Z=O(h) such primes per pair; for each q the number of possible prime roots in (X,2X] satisfying m²=-d or m²=d modulo q (according to sign convention) is at most 2(X/q+1), since q<X and m is a unit. Over O(L^8) pairs the union bound is O(L^8 h (X/Z+1))=o(X/L^A) for every fixed A. Use d=u-V so the equation here is m²=-d. This proves privacy of every q>Z across distinct displacements. Duplicate representations of one displacement are not treated as distinct residuals; within a fixed original offset the competing V are injective. Removing the negligible exceptional roots and thin original strips preserves both conclusions in §2.

## Scope
This is a positive almost-prime result for the ORIGINAL eligible input and witness indices, including simultaneous coprimality and squarefreeness. The factor count for an arbitrarily small density loss is bounded but not a small explicit constant. Nothing in the fundamental lemma or BV provides the parity-sensitive lower bound required to replace these rough competitors by primes. Unrestricted H1/H2 and A154258 remain OPEN. Not formalized in Lean.

References: T. Tao, [254A Notes 4: Some sieve theory, Lemma 17](https://terrytao.wordpress.com/2015/01/21/254a-notes-4-some-sieve-theory/); the classical Bombieri–Vinogradov theorem; the preceding W47 near-power-roughness-bv.md and cited exact W47 notes.
