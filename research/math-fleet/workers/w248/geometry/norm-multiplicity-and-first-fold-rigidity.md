# Norm and geodesic multiplicity constrain early congruence collisions

Let W be an integral matrix at distance d for the signed generating set S,S^-1,T,T^-1. Write N(W) for its number of based literal shortest signed strings. Let phi=(1+sqrt(5))/2, lambda=1+sqrt(3), gamma=log(phi)/log(lambda), and use the Euclidean operator norm. There is an absolute constant C for which

    ||W|| N(W)^gamma <= C phi^d.

In the projective group with three letters the same formula holds with gamma=1, with its own projective metric and multiplicities. The exponential order is attained by the alternating singleton positive-core maximizers from dd98194a424ea3f3a1fc4e906d5a504ee07ab5c8.

Indeed, in a strictly positive R,L core with j runs of lengths k_1,...,k_j the exact length in its selected orientation is sum(k_i)+j-1+l+e for two bits l,e. Each individual R or L letter has operator norm phi, hence ||W||<=phi^sum(k_i). The positive two-state word recurrence bounds N(W)<=C lambda^j in the signed convention and <=C phi^j in the projective one. Multiplying gives the claim. Zero-entry matrices have norm O(d+1) and at most 2(d+1) signed geodesics, which is absorbed by the exponential bound. In a singleton alternating positive core, successive transposed pairs give operator norm exactly phi^j and the literal word count grows as a fixed multiple of lambda^j (or phi^j projectively) in the maximizing orientations.

## A finite injectivity region for high-multiplicity endpoints

Write alpha=((3+sqrt(13))/2)^(1/4), so the integral operator norm of a length-d spelling is at most alpha^(d+1). Assume 2d<n and n>=3. If W and a distinct integral V of length at most d have equal signed image modulo n, then K=W V^-1 is a nonidentity principal congruence matrix. Its trace is 2 modulo n^2 by the determinant expansion. A nonidentity parabolic principal class has projective translation width at least n, hence cannot have length <=2d. Indeed a parabolic is an integral conjugate of +/-T^q; its nonzero unipotent part is q times a primitive integral nilpotent, so n divides q and the minimum length in its conjugacy class is |q| (cyclic reduction in the modular group). The same argument with either signed representative works for projective equality. Thus K is hyperbolic and |tr K|>=n^2-2. Since ||V^-1||=||V||, we obtain

    (n^2-2)/2 <= ||K|| <= ||W|| alpha^(d+1).

Consequently every such W satisfies N(W)^gamma <= C' (alpha phi)^d/n^2. In particular an endpoint carrying at least any fixed positive fraction of the largest signed (respectively projective) multiplicity at radius d has ||W||<=C'' phi^(d/2) by the sharp maxima formula. It retains its true distance and every one of its integral shortest words, without a second integral endpoint, at all sufficiently large n whenever

    d <= c log n,   c < 2/(log(alpha) + log(phi)/2).

The constant is about 3.71. This applies separately to each concrete high-multiplicity matrix, beyond the worst-case unrestricted injectivity coefficient 1/log(alpha). It gives no promise that a finite endpoint coming from several smaller-multiplicity matrices cannot collect additional words.

## Near-optimal trace forces near-uniform signed multiplicity

Fix an upper bound on d-log_alpha(n). For any colliding W at that distance, the preceding lower bound on its norm implies ||W||>=c alpha^d with c depending only on that excess. For large n it cannot be a zero-entry matrix. Put lambda_k=(k+sqrt(k^2+4))/2, the norm of T^k. The quantity log(lambda_k)/(k+1) is strictly maximal over positive integers at k=3, with maximum log(alpha). The gap from all other integer k is positive: as a real function, differentiate asinh(k/2)/(k+1), whose derivative numerator is strictly decreasing, then compare k=2,3,4. Submultiplicativity of the positive core gives

    sum_(i: k_i!=3) (k_i+1) = O(1),   j=d/4+O(1).

More generally both error terms are O(1+u) if ||W||>=alpha^d exp(-u). Every run of length at least two resets the weighted count pair to (v,mu v) when the previous shorter/longer counts are u0,v, while a singleton gives (v,mu(v+u0)); these two outputs have uniformly bounded ratio in each orientation. Consecutive nonsingleton runs hence multiply their continuing longer count by exactly mu at every step. There are only O(1) singleton exceptions in the bounded-norm-defect regime. With mu=1 this makes the actual projective geodesic multiplicity O(1); with mu=2 the actual signed multiplicity is between constant multiples of 2^(d/4). The constants depend only on the allowed excess.

At a first even congruence fold r=log_alpha(n)+O(1), the exact midpoint bijection of 657e74e19658e9b5371c849c7823bfee50d91a3c now compares based shortest nonidentity signed principal-relator strings with 2^(r/2) times the number of ordered pairs of **distinct integral signed radius-r matrices** identified in the quotient. Each ordered pair contributes the product of its two individual signed multiplicities. Projectively the corresponding weight per ordered pair is bounded above and below by constants. This applies with arbitrary multiple fibers, without dividing words by cyclic shifts.
