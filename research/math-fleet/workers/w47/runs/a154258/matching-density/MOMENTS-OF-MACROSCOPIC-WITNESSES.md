# Moments of witnesses with a macroscopic Fibonacci summand

Let B_δ(n) count the admissible prime-and-index witnesses n=p+F_s+F_t² with n−p≥δn, for fixed 0<δ<1. For every positive integer k there is a constant C_(k,δ) such that

    (1/X) Σ_{X≤n≤2X} B_δ(n)^k ≤ C_(k,δ)

for all sufficiently large X. The same bounded-moment conclusion, with constants depending on the progression, holds in every fixed arithmetic progression. In particular the upper relative density with more than J such witnesses is O_(k,δ)(J^(−k)) for every fixed k. The total number of all admissible witnesses R(n) satisfies (1/X)Σ(R(n)/log X)^k ≪_k 1. These upper bounds concern the actual ordinary primes. No independence assumption is used.

## High moments for the Fibonacci difference factor

Write f_i=F_i^e for e=1 or 2, i≥2, and W(d)=∏_{p|d}(1+1/p) for positive integers d. For every fixed real A≥1,

    Σ_{2≤i≠j≤L} W(|f_i−f_j|)^A ≪_A L².

More generally use ∏_{p|d}(1+B/p) for any fixed B>0. The f_i are strictly increasing. A nonzero difference has size at most exp(C L); the contribution of primes above L² to its product is uniformly bounded, since there are O(L) distinct prime factors in total. For smaller primes expand the product as Σ_{d|f_i−f_j} μ²(d)B^ω(d)/d, with all p|d at most L². For odd p≠5 every fixed residue f_i mod p occurs in at most eight classes in a full Fibonacci state period τ(p), by the two parity quadratics and, for e=2, taking two square roots. The two exceptional primes have bounded periods. For d>1 write T(d)=max_{p|d} τ(p); counting using only a prime realizing the maximum gives O(L + L²/T(d)) ordered pairs for this d. Constants are absolute and e≤2.

The contribution of the L term is ≪_B L∏_{p≤L²}(1+B/p) ≪_B L(log(2L))^B ≪_B L². For the T(d) term, every p with τ(p)≤y divides ∏_{1≤j≤y} F_j, whose logarithm is O(y²). There are O(y²) such primes; the product ∏(1+B/p) over them is bounded by that over the first O(y²) primes, which is O_B((log(2y))^B) by Mertens and the prime number theorem. Summing over dyadic T(d) shows Σ_{d>1} μ²(d)B^ω(d)/(d T(d)) < ∞. This also bounds W^A since (1+1/p)^A≤1+B_A/p for a constant B_A. Zero differences are excluded throughout.

## Uniform simultaneous prime upper bound

For k distinct integer shifts h_i in [0,2X], the count of X≤n≤2X with all n−h_i prime is at most

    O_k( X/(log X)^k · ∏_{i<j} W(|h_i−h_j|)^{C_k} + X^(1/4) ).

For clarity, use Montgomery's arithmetic large sieve, in the form of Theorem 1 in E. S. Croot III and C. Elsholtz, Acta Mathematica Hungarica 103 (2004), https://www.math.tugraz.at/~elsholtz/WWW/papers/papers16actamathhungarica.pdf . Take Q=floor(sqrt(X)) and z=Q^(1/(4k)). A prime residual at most z gives at most k z exceptional inputs. For every prime 2k<p≤z let ν(p) be the number of distinct shift classes there, and put ν(p)=0 outside the range. The other inputs avoid ν(p) classes. The large-sieve denominator is Σ_{d≤Q} μ²(d)∏_{p|d}ν(p)/(p−ν(p)). It is at least half of its full Euler product for large X. Indeed under the normalized product weights each prime is selected with probability ν(p)/p, so E[log d]≤k Σ_{p≤z}log(p)/p≤k(log z+O(1)), less than half log Q. Markov's inequality proves the claim. Translating the input interval does not change the class counts.

The large sieve bounds the count by O(X∏(1−ν(p)/p)). At primes not dividing any shift difference ν(p)=k. Mertens gives O_k((log X)^(−k)) from the full baseline product ∏_{2k<p≤z}(1−k/p). At a collision prime, the ratio is at most 1+O_k(1/p) since p>2k. Charge this ratio to a pair with equal shift residues. Enlarging C_k bounds it by (1+1/p)^{C_k}. This proves the displayed bound, including its uniformity in all translates and shifts.

## Uniform moment bounds for a row or column

For a fixed c≥0 and e=1 or 2 consider witnesses n−c−F_i^e prime with i≥2, c+F_i^e≤2X. Let Y(n) be the count. There are L=O(log X) relevant indices. The average falling factorial of order k of Y counts distinct ordered tuples of indices. For each tuple apply the k-shift bound with h_a=c+F_(i_a)^e; the common shift c cancels in every difference. By Hölder over the index tuples, the average of ∏_{a<b} W(|f_(i_a)−f_(i_b)|)^{C_k} is O_k(1). Indeed take exponent k(k−1)/2 for each pair and use the proven pair-moment bound. For k=1 the product is empty and the ordinary prime bound suffices. Summing over tuples yields an O_k(1) mean factorial moment because L^k/(log X)^k=O_k(1), and L^k X^(1/4)/X tends to zero. Ordinary moments are finite nonnegative linear combinations of these factorial moments, so E[Y^k] ≪_k 1 independently of c. Bounds remain valid on arbitrary subsets of the indices.

If n−p≥δn one of F_s,F_t² lies in [δX/2,2X]. Binet bounds give only O(1+log(1/δ)) relevant rows and columns in that slab, independently of X. Convexity for their sum proves the asserted bound on B_δ. Applying the same inequality across the O(log X) possible choices of s gives the moment bound for R(n)/log X. Restriction to a fixed progression costs at most a constant factor depending on its step. The constants here are for each fixed k and do not assert an exponential tail uniformly in k. The pointwise representation problem remains open.
