# Fewer than one in 10^19 moduli can support any counterexample residue class

For every Q≥1, fewer than Q/10^19 moduli q≤Q have even one unsupported residue and compatible parity for A154258. This sharpens the earlier 5Q/10^18 bound at `69193c40fdd087968f5a45c58a3727b20c07d030`. The same bound applies to moduli admitting an arithmetic progression entirely of counterexamples. It counts moduli without averaging out the choice of residue or parity.

Let Y=10^74 and k(q) count the odd prime factors of q not exceeding Y. Write V(q)=Σ_{p|q,p>Y}1/T_p. The deterministic proof there, now using the actual B(k)=6·3^k, shows q has full support whenever k≤35 and 8B(k)^2 V(q)≤1. In fact escaping admissible index pairs have lower grid density ≥1/(2B(k)^2) for each residue.

**Weighted tail.** For q uniform in [1,Q], expand 9^k(q)=∏_{3≤p≤Y}(1+8·1_{p|q}). Every divisibility condition in V uses a prime outside this product. The exact upper bound for the frequency of pd|q is 1/(pd). Therefore
$$
\mathbb E[9^{k(q)}V(q)]\le \prod_{3\le p\le Y}(1+8/p)\sum_{p>Y}1/(pT_p).
$$
In the dyadic interval [P,2P) with P=2^jY, the primes of each order t≤√P divide F_t. Their contribution is ≤log(2)/(P log P) for each t. The product of the primes in this block divides the central binomial coefficient (2P choose P), which is ≤4^P; the endpoints here are composite. Thus the number of primes in the block is ≤2P log(2)/log P. The total contribution from orders greater than √P is ≤2 log(2)/(√P log P). Summing both estimates over j gives Σ_{p>Y}1/(pT_p) < 8/(√Y log Y) because 3 log(2)/(1−1/√2)<8. Markov at 8B(k)^2V(q)>1 costs at most 2304 ∏(1+8/p)/(√Y log Y).

**A divisor moment for the head.** If k(q)≥36 then (k(q) choose 32)≥(36 choose 32)=58905. The mean of this binomial coefficient is bounded by the coefficient of z^32 in ∏_{3≤p≤Y}(1+z/p). Put S={3,5,7,11,13,17,19,23,29,31}. By Rosser–Schoenfeld (3.20), the full odd-prime harmonic sum through Y is less than 2451/500. If L=2451/500−Σ_{p∈S}1/p, the 32nd coefficient is at most the 32nd coefficient of
$$
\prod_{p\in S}(1+z/p)\exp(Lz).
$$
This is coefficientwise domination: the elementary symmetric sums from the other primes are bounded by L^j/j!. It needs no independence assumption about divisibility.

For the tail, use ∏_{3≤p≤Y}(1+8/p) ≤ 2^45 ∏_{p∈S}(1+8/p), since 8L<45 log 2. Also log Y>148. Both probabilities are now bounded by rational numbers. The 32nd coefficient divided by 58905 is below 7.62·10^−20; the weighted tail is below 1.42·10^−20. Their sum is strictly below 10^−19.

`rare-modulus-weighted.py` checks the arithmetic using exact fractions, including lower Taylor sums for the two needed exponential bounds. `ModulusConstants.lean` encodes the same strict rational inequality using natural numbers. `weighted-constants.json` records the exact numerator and denominator of each term as checked in a separate arbitrary-precision JavaScript calculation. The full prime-cover exclusion, density argument and prime reciprocal estimate are separate prerequisites. Rosser and Schoenfeld, p. 70, https://denisevellachemla.eu/Rosser-Schoenfeld-1962.pdf#page=7 .
