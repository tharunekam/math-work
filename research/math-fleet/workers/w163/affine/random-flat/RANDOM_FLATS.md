# Exact joint flat probabilities and random-lift obstruction

Internal W163 research, extending the exact single-flat rank in ../README.md. This is a structural probabilistic obstruction, not an external originality claim or a solution of the mixed triple endpoint. The second moment and Gaussian-binomial estimates are standard methods. Prior pivot-locality obstruction does not assume randomness; the results here specifically address independent uniform signs, without a degree or locality condition.

## 1. Exact joint law for uniform direction templates

Let V=F2^m, t independent fair bits on its two-dimensional linear subspaces. Write C(U) for even tetrahedron parity on a linear subspace U. This event also guarantees every affine coset of U compatible. Define
  L(d)=(2^d-1)(2^d-2)/6,
  r(d)=L(d)-2^d+1+d.
For d=0 this gives r=0. By the preceding splitting argument, compatible restrictions are exactly line coboundaries of functions on nonzero vectors; the rank is r(d). Thus P(C(U))=2^-r(d).

**Joint law:** if dim U=d, dim W=e and dim(U intersection W)=j,
  P(C(U) and C(W))=2^(-r(d)-r(e)+r(j)).
Proof: the two sets of random bits intersect precisely on the lines of J=U intersection W. Conditional on a compatible signing on J, every such signing has the same number of extensions to compatible signings on U: extend a vertex primitive from J to U arbitrarily, and note that restriction on the subspace of line coboundaries is a surjective linear map. Consequently the conditional probability is 2^(-r(d)+r(j)), independent of the particular compatible signing. The remaining line variables of U and W are independent conditioned on J. Multiply by P(C(J)). This also covers zero-dimensional intersections and the diagonal U=W. No assertion of independence for pairs sharing a rank-positive intersection is used.

## 2. Sharp first/second moment window

Let X_d count compatible d-dimensional linear subspaces. Then E X_d = [m choose d]_2 2^-r(d). For fixed U, random uniform W of dimension d, the joint law gives the exact normalized variance
  Var(X_d)/(E X_d)^2 = sum_{j=0}^d P(dim(U intersection W)=j) (2^r(j)-1).
Indeed the ordered-pair expectation is the mean of the joint law, including diagonal terms.

The probability that a given j-dimensional subspace of U lies in W is
  product_{i=0}^{j-1} (2^d-2^i)/(2^m-2^i) <= 2^(-j(m-d)).
The number of candidate J in U is at most 4*2^(j(d-j)), from the product formula for Gaussian binomials: the product of (1-2^-i) for i>=1 is greater than 1/4 (first two factors give 3/8, remaining product >=1-sum_{i>=3}2^-i=3/4). A union bound yields P(intersection dimension >=j) <= 4*2^(-j(m-2d+j)).

The differences r(i+1)-r(i)=(2^i-1)(2^i-2)/2 are nondecreasing for i>=0; hence r(j)/j <= r(d)/d for 1<=j<=d by monotonicity of the averages of initial segments. For any fixed epsilon in (0,1) with m>2d and r(d)<=(1-epsilon)d(m-2d), the variance bound is at most
  4 sum_{j=1}^d 2^(-epsilon*j*(m-2d)) <= 4/(2^(epsilon*(m-2d))-1).
Chebyshev therefore bounds P(X_d=0) by this expression. Conversely E X_d <=4*2^(d(m-d)-r(d)), so the probability that any compatible d-flat exists is bounded by the latter quantity. These are explicit sufficient inequalities, not a claim of a single exact integer threshold.

For example take d=floor(log2(m log2 m)/2) for m tending to infinity. Then 2^d >= sqrt(m log2 m)/2, r(d)<=(m log2 m)/6+d, and d(m-2d)~(m log2 m)/2. The second moment applies with epsilon=1/2 eventually. Thus with probability tending to one a fully independent direction template has a compatible set of size at least sqrt(m log2 m)/2. This eliminates an asymptotic gain from typical uniform templates even when their tails are completely dense and have high intrinsic degree; their m/k^2 is O(1/log m) when k is the first forbidden size. The first moment likewise bounds the maximum compatible *flat* size by O(sqrt(m log m)) with high probability, by taking d=ceil(log2(m log2 m)/2)+1 (then 2^(2d)>=4m log2 m and r(d)~2^(2d)/6, while d(m-d)~m log2 m/2). It does not bound nonflat compatible sets.

## 3. Exact conditional joint law for binary graph lifts

Now fix an arbitrary old template t on F2^m; randomness only in its new crossing graph g. For each compatible h-dimensional linear subspace H of the old space, each coset C=x+H determines the crossing (h+1)-space U_C=(H,0) union (C,1). On H select a primitive f with f(0)=0 whose line coboundary is t restricted to H. A lift U_C is compatible precisely when
  g(a,b)=f(a+b)+v(a)+v(b) for every distinct a,b in C
for some vertex function v on C. Indeed a primitive on the full (h+1)-space restricts to a primitive on H, differing from f only by an additive map. Extend that additive map to the full space and subtract to align; conversely define the primitive on crossing vectors by v. This directly characterizes each conditional event in the new graph without any random old-template hypothesis.

Put n=2^h and b(h)=(n-1)(n-2)/2. The number of admissible assignments on the complete graph of C is 2^(n-1) (switching functions modulo constants). Thus P(U_C compatible | t)=p_h=2^-b(h). For fixed H the 2^(m-h) different cosets are vertex-disjoint and use disjoint crossing edges, so the number of surviving lifts is *exactly* Binomial(2^(m-h),p_h), not an approximation. In particular
  P(no surviving lift of H | t)=(1-p_h)^(2^(m-h)) <= exp(-2^(m-h-b(h))).
When m-h-b(h) tends to +infinity, an independent random graph almost surely doubles this compatible flat. Complete suppression of all such lifts therefore needs engineered graph dependence, even conditioned on the worst possible old template possessing this H.

More generally consider two affine cosets C=x+H and D=y+K, with H,K internally compatible, and let J=C intersection D. If J is empty their lift tests use disjoint edge variables, so they are independent. Otherwise J is an affine space with direction H intersection K and dimension j. Their required edge patterns on J have identical switching classes: the two f primitives restrict to line primitives on H intersection K and differ there by a linear function, which on J is the edge difference of an affine vertex potential. Restrictions from either complete switching class to this common class are surjective and have constant fibers, by arbitrary extension of potentials. Thus exactly
  P(U_C and U_D compatible | t)=p_h p_k/p_j.
For a point or two-point intersection p_j=1; dependence begins only when j>=2. This gives an exact variance formula for any deterministic family of internally compatible old directions and crossing cosets, conditional on the old t. It uses no assumption that the old directions themselves are randomly generated. It also explains why using independent row/coset survival estimates across *different* directions is generally invalid.

## 4. Next mathematical step

The conditional overlap kernel provides an explicit objective for a nonuniform graph construction: drive all coset events below the uniform-law scale simultaneously across the surviving old subspaces, or show a deterministic obstruction using their incidence. The random-flat theorem is a negative result for independent ensembles only, and gives no universal bound for arbitrary t, nor an upper bound on the unrestricted Ramsey number. Root open. Independent GF(2) row-rank audit accompanies this note; Lean companion covers algebraic parity and recurrence helpers, not the entire analytic proof.
