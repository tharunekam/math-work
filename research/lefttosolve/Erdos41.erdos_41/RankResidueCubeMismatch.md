# A rank-residue obstruction across many primes for arbitrary cubic-span B₃ rows

Let a_i (1≤i≤N) be distinct sites of an ordinary B₃ row in any integer interval of length H≤D N³. The order need not be increasing. For each of a set of ≍log N/loglog N primes p of size ≍log N one may independently prescribe an arbitrary bijection π_p:F_p→F_p, a nonzero scale u_p and a shift v_p. For all but
```
O_D( N exp(−c sqrt(log N)/loglog N) )
```
indices i, the comparison
```
a_i ≡ u_p π_p(i modulo p)³ + v_p   (mod p)
```
fails at least c sqrt(log N)/loglog N times, for a suitable absolute c>0. The estimates are uniform over the entire collection of chosen permutations and parameters, which may depend on the row. A rank interval of length N may start anywhere since shifting the rank is included in each π_p. Bounded output representation multiplicity g changes the absolute prefactor by O(g^(1/9)).

This is an exact finite modular condition for any hypothetical unrestricted positive-liminf row of height O(N³) at its N-th element. It imposes no closeness to a real cubic and permits corruptions in the individual modular coordinates. It leaves rows with unrelated residue patterns entirely possible.

## The precise finite estimate

Use any collection P of distinct primes with Δ=∏p≤N. Suppose for each p there is a nonnegative weight m_p on F_p³, with all one-coordinate marginals equal to p², supported on x³+y³+z³=0, and bounded by p(1−δ_p) for 0<δ_p≤1. Let G be the indices satisfying the displayed comparison simultaneously at every p. For an injective row drawn from a B₃[g] set,
```
|G|/N ≤ [384 g (3H+1+Δ)/N³]^(1/9) exp(−Σ_p δ_p /18).
```
Here the constants permit closed integer intervals of diameter H.

For i,j,k∈G take the kernel K=∏_p(1+m_p(π_p(i),π_p(j),π_p(k))). The permutations preserve one-coordinate marginals. Proposition 4.3 of Croot, Mao, Pohoata, Sheffer and Yip, “A combinatorial large sieve for Sidon sets, distances, and norm forms”, arXiv:2606.17487v2, applied to three independent uniform indices of G modulo Δ, yields
```
Σ_(i,j,k∈G) K ≥ 2^|P| |G|⁹ /(2N)^6.
```
Indeed each rank residue modulo Δ has probability ≤ceil(N/Δ)/|G|≤2N/(Δ|G|), so its entropy deficit from uniform is at most log(2N/|G|). This is the paper's argument for its inequality (13), applied to rank labels only. The map i↦a_i need not be a polynomial.

For the upper bound, a nonzero local factor m_p forces the physical output s=a_i+a_j+a_k to satisfy s≡3v_p modulo p. Every integer s occurs from at most 6g ordered index triples. Expand the product over all divisors d of Δ. The selected congruences specify one residue modulo d, so at most (3H+1)/d+1 integer outputs qualify. Consequently
```
Σ K ≤ 6g Σ_(d|Δ) [∏_(p|d) p(1−δ_p)] ((3H+1)/d+1)
    ≤ 6g (3H+1+Δ) ∏_(p∈P)(2−δ_p)
    ≤ 6g (3H+1+Δ) 2^|P| exp(−Σ δ_p/2).
```
Comparing the two estimates proves the finite claim. An empty G satisfies it directly.

## Noisy coordinate agreement

For each i let b_i count failed prime comparisons. Independently retain each prime of P with probability 1/2. The probability that row i agrees at every retained prime is 2^(−b_i). Apply the finite bound to the retained collection, replacing its product modulus by the original Δ in the prefactor. Independence gives
```
(1/N) Σ_i 2^(−b_i)
 ≤ [384 g (3H+1+Δ)/N³]^(1/9) ∏_p (1+exp(−δ_p/18))/2
 ≤ [384 g (3H+1+Δ)/N³]^(1/9) exp(−Σ_p δ_p/72).
```
For the last step use 1−exp(−x)≥x/2 on [0,1] and 1−y≤exp(−y). The fraction with b_i≤Σδ_p/(144 log 2) is at most that prefactor times exp(−Σδ_p/144).

## Arithmetic supply of local templates

Croot et al., Section 4.3, take Y=0.1 log N and primes p∈[Y,2Y], p≡1 mod 3, at which the Fermat cubic E has trace −a_p≥0.1 sqrt(p). Their equation (15) proves |P|≫Y/log Y and log Δ≤(0.2+o(1))log N. Their equations immediately following (15) give the required normalized marginal weights with δ_p≥c₀/sqrt(p). Inserting these facts proves the opening simultaneous-mismatch statement. Primary source: https://arxiv.org/html/2606.17487v2 . The finite divisor and matching estimates above use only those explicit local weights and Proposition 4.3, avoiding any assumption that an arbitrary rank-to-site map meets the polynomial hypothesis in their Theorem 4.1.