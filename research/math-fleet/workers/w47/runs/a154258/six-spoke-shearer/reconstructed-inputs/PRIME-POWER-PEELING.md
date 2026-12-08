# Unbounded prime-power extensions of the eight-spoke Fibonacci model

Let P={7,11,13,17,19,23,29,31} and Q=6,685,349,671 be their product. Take any finite collection of odd primes p whose Fibonacci state periods divide one of the integers
\[
  6Q,\qquad 6Qq^e\quad(e\ge1),
\]
where q may be any prime at least 500,000,000,000,000,000,000,000,000. Distinct primes p may use different q and e. For either integer input parity and every choice of residues modulo these p there exists an eligible pair of Fibonacci indices for which the residual avoids every p. The number of external primes q, their sizes and their exponents are unbounded. For each external coordinate, at least the fraction in prime-power-peeling.json of its two-index grid survives, uniformly in the fixed core tuple. Each p is assigned to at most one external coordinate in this first theorem. A second result below permits interactions among external coordinates. Both results concern the original Fibonacci residual.

## A conditional bound on a whole external prime-power coordinate

Let B be a positive odd integer, q an odd prime coprime to 6B and suppose all current periods divide 6Bq^E. Fix the two indices modulo 6B, retaining even ordinary index and the required input/squared-index parity. Vary each index independently over its q^E-coordinate. For each prime with q-part exactly n=q^e in its state period, the two changing torus coordinates independently range over full order-n cosets, equally often. Indeed one index gives a nonzero multiple of the stride 6B in the exponent of a Fibonacci eigenvalue and the squared index gives twice that stride. Both strides have q-adic valuation zero. Squaring introduces a parity-dependent constant in the residual, which is fixed here.

All these primes split. An odd inert prime would give alpha^(p+1)=-1 with p+1 even and hence state period divisible by four. The prime 5 has period 20. With gamma=alpha^2, the order of gamma divides 3Bn and has q-adic part n. The split primes satisfy p=1 modulo 2n. Each such p divides the positive integer
\[
 J=\alpha^{-3B(n-n/q)}\frac{\gamma^{3Bn}-1}{\gamma^{3Bn/q}-1}.
\]
The geometric sum has q terms and the shift by the even power of the unit alpha makes it invariant under conjugation. Its denominator before taking the geometric sum is nonzero in the split residue field. Furthermore J is less than 2 alpha^(3Bn), since gamma^(-1)<1/2. From alpha^10<128 we have log_2 J < 1+(21/10)Bn.

Let K count the distinct primes in this layer and write R for a chosen lower bound for q. If K>=n, their ordered product is greater than (2n)^K K!, which is at least (2nK/3)^K and hence at least (2n^2/3)^K. Here K! >= (K/e)^K follows by integrating log x and e<3. Consequently, for every e including the alternative K<n,
\[
 K/n\le C=\max\left(1,\frac{1/R+21B/10}{L}\right),\qquad L=\lfloor\log_2(2R^2/3)\rfloor.
\]
No primality assumption about a cyclotomic cofactor is needed.

At most 2u candidate primes have p<=4nu, since p=1 modulo 2n. Each fixes at most n of the n^2 grid points. For each squared coordinate the even ordinary coordinate is injective on its coset: a collision would force x x'=-1, whereas both x and x' have odd order. For larger p apply Corvaja and Zannier, Proposition 2, equation (22), to the split curve in torus-characteristic-bounds.md, using the two order-n cosets, a=b=2n, h=k=u and H=u(u+2). The requirements are 4nu<p and u<2n. This bounds the number of forbidden pairs by
\[
 8n/(u+2)+2(H-1).
\]
Coset representatives and the target can be arbitrary within the fixed core. The bound uses geometric points on the normalization, including preimages of any singular affine point. The same proof of absolute irreducibility and trivial isogeny stabilizer applies since n is odd and p>5.

Choose integers m>=1 and t>=2 with R>=t^3 and m<2R. Put u=m t^(e-1) on layer e. In particular u<2n on all layers. From the small and large prime estimates the bad fraction is at most
\[
 {2u\over n}+C\left({8\over u+2}+{2(u^2+2u-1)\over n}\right).
\]
Each term is bounded above by t^(-(e-1)) times its following layer-one upper bound. Summing the infinite geometric series gives the uniform ceiling
\[
 V(B,R,m,t)={t\over t-1}\left({2m\over R}+C\left({8\over m}+{2(m^2+2m)\over R}\right)\right).
\]
If V<1, a positive fraction of the full q^E grid avoids every such prime in every layer simultaneously. Earlier-stage events see only the fixed coordinates. Chinese remaindering realizes any surviving two-coordinate choice as actual indices at least two.

## Core, arbitrary extensions, and interactions

For B=Q, R=5 times 10^26, m=10^9, t=10^8, L=176. Exact arithmetic gives
\[
 1-V = 156858050385127600483333333333333332833333333 /
        3666666630000000000000000000000000000000000000 > 0.0427.
\]
The six-through-eight-spoke certificate supplies a surviving tuple on 6Q for any prescribed input residues. Missing internal prime supports are empty events. Fix that tuple, then choose the two indices on each q-coordinate independently. This proves the first theorem including arbitrary exponents. Multiple appearances of one q count in its single geometric series.

More generally choose q_1,...,q_k with finite exponent ceilings E_i. Write B_1=Q and B_j=Q times the product of q_i^E_i for i<j, with every q_j coprime to 6B_j. Whenever each q_j admits a successful budget V(B_j,R_j,m_j,t_j)<1 with R_j<=q_j, *all* primes with state period dividing 6Q times the product of all q_i^E_i may be used simultaneously. Starting with a surviving core tuple, assign the coordinates in order. Each event is checked exactly when its last external coordinate is assigned. Later lifts preserve all previously checked events. In particular arbitrary interactions and arbitrary finite dimension are possible. For any fixed previous B there exist arbitrarily large allowed q: take an integer m>=100(B+1), t=2 and send R to infinity. The factor C ultimately equals one and 16/m<1.

## Consequence for actual prime representations in arithmetic progressions

Take any fixed even modulus M whose odd prime divisors belong to either family just proved. All exponents of these primes in M are arbitrary. For *every* class a modulo M, use the prescribed residues a modulo each odd p and choose the squared-index phase according to the parity of a. This gives indices s,t>=2 with eligible Fibonacci parity and gcd(a-F_s-F_t^2,M)=1. Coprimality depends only on the prime divisors of M. In particular every class of every such fixed M is locally admissible.

The fixed-progression second-moment theorem in local-density-height/RESEARCH.md at 9205de244b37db9abb0bf2bee0e5033e26876910 therefore applies in every such class. For each class a, some c,delta>0 give at least delta X represented members up to X for all sufficiently large X for which every eligible representation has max(s,t)>c sqrt(log n). Here the minimized height is the maximum of the two indices. A single fixed squared index can be used for the positive-density lower bound. This is a statement about actual prime summands in each of these progressions. An individual surviving modular pair by itself only certifies coprimality. Prime existence at every individual n remains open.

The geometric estimate uses Corvaja–Zannier, *Greatest common divisors of u − 1, v − 1 in positive characteristic and rational points on curves over finite fields*, JEMS 15 (2013), DOI 10.4171/JEMS/409. The analytic density input uses the fixed-class prime number theorem and the usual upper-bound sieve for prime pairs. The exact fraction can be replayed with node prime-power-peeling.js. No native Lean verification of the geometric estimate or the density theorem is claimed.
