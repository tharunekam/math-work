# Simultaneously sharp cubic windows inside one complete signed B₃ row

The window examples of CubicDiagonalHoleCorrection.md can all be realized along subsequences of **one** infinite row. Every prescribed finite ordinary B₃ set F⊆ℕ extends to an ordinary B₃ row A satisfying

$$
A+A-A=\mathbb Z,\qquad \liminf_{H\to\infty}a(H)/H^{1/3}=0,\quad
\limsup_{H\to\infty}a(H)/H^{1/3}=1/3 .
$$

For every integer k≥1 the same A has a sequence H→∞, with n=a(H), such that
$$
\frac{n}{H^{1/3}}\longrightarrow100^{-1/3}2^{-k},\qquad
|[0,H]\setminus J(A)|\le L(n)+(1+o(1))n^3/k^2.
$$
Here J(A)={2a−c:a,c∈A} and L(n) is the exact unrestricted minimum from SharpPositiveDiagonalHoles.md. In particular the optimal inverse-square logarithmic order at prescribed small λ can be witnessed recurrently in a single genuine B₃ row. Its lower cubic density is zero.

## Making an entire extension available as modular residues

For a given finite old row S with m vertices and maximum M, choose an arbitrarily large prime q>max(3,3M). Wang and Yang use
$$
f_q(u)=9q^2u+3q[u^2]_q+[u^3]_q,\qquad 0\le u<q,
$$
and prove that S together with the points R_u=18q³+q+f_q(u) remains ordinary B₃. The same proof permits zero in S: sums with different numbers of new terms occupy disjoint intervals, and equal numbers of new terms use the gap greater than q between unequal sums of one or two new sites. This is their Proposition 2.3 and Lemma 3.1, https://arxiv.org/abs/2611.01871 .

Every old and new site is below 28q³. Thus every sum of three lies in [0,84q³), and the union is already B₃ **modulo** v=100q³. Retain all old sites in their original positions, take any selection of new residues, and independently choose any integer representative of each selected new residue. The union remains genuinely B₃: reduction of any equal triple sums modulo v gives the very same multiset of old and new residues, which identify the retained actual sites one-to-one.

## One prepared stage

Choose k and let t=2⌊q/(2k)⌋. Use kt fresh residues R_u and H=8^k v. Randomly lift just those residues into the left and right bands as in CubicDiagonalHoleCorrection.md, with t/2 points of each side for each of the k boundary-radius bands. All new sites are in [v,H]. The proof of that note uses only uniqueness of the residues and the independent choices of multiples of v; it gives a lifting whose interior proper unequal-positive labels formed solely from new vertices number at most L(kt)+(kt)³/k². The old vertices can create at most 3m(m+kt)² further proper labels in this interval, by charging a slot occupied by an old vertex. The full prefix size is now n=m+kt.

Saturate every previously unrepresented integer in [−H,H] by the remote diagonal step of PrescribedSignedDiagonalBasis.md, always choosing the base beyond 2H and large enough for the current row. Inside the window this adds just the intended target and gives it equal-positive type. Thus the actual number of positive diagonal holes is bounded by L(kt)+(kt)³/k²+3mn², and all subsequent extensions preserve the type of each signed label through H. They also preserve the prefix cardinal because their sites lie above H. Canonicity of every proper signed representation is essential here. The fresh bases for individual saturation steps can be chosen so large that the normalized count anywhere from the first vertex of such a step to its last is <1/j, where j is the current stage index: each step adds just two sites and the previous sites are finite. Between new vertices the normalized count is decreasing.

## The iteration and its envelopes

Cycle through k by a sequence visiting each positive integer infinitely often. At outer stage j choose q sufficiently large compared with k and previous row size and maximum: for example impose m k²/q<1/j and q>j²(k+M+1). Then m/q→0, the window count divided by H^(1/3) tends to 100^(−1/3)2^(−k) for each fixed k, and 3mn²=o(n³/k²). Since L is nondecreasing, this proves the specified hole estimate. During the entire fresh prepared block the count above its first vertex has normalized ratio at most (m+q)/v^(1/3)=100^(−1/3)+o(1)<1/3. The preblock interval cannot increase the ratio.

Interleave between prepared stages ordinary Wang–Yang blocks with primes chosen arbitrarily larger than the old size and maximum. Their last vertex has normalized count tending to 1/3. At an internal vertex 18q³+q+f_q(u), put τ=u/q. The denominator is at least q(18+9τ)^(1/3) and the count at most m+u+1. The bound τ/(18+9τ)^(1/3)≤1/3 holds on [0,1], since 3τ³≤2+τ there. The remaining (m+1)/q term vanishes uniformly. No other stages or gaps raise the upper limit. Immediately before these ordinary blocks the ratio tends to zero. Since prepared windows tend to infinity and are saturated, every integer belongs to A+A−A. All stages extend finite ordinary B₃ rows, so their union has the full ordinary property.
