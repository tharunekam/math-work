# Physical CRT entropy of a near-critical B₃ row in translated cube residues

Let A be any finite B₃[g] row of n distinct integers in an interval of diameter H. For a collection P of different primes put Δ=∏p. Choose u_p≠0 and v_p in F_p independently. Let ν_p be the law of u_p X³+v_p for uniform X∈F_p, and let μ be the law of a uniform member of A modulo Δ, expressed in its Chinese-remainder coordinates. For the local Fermat weights and defects δ_p specified in RankResidueCubeMismatch.md one has the following lower bound on relative entropy (natural logarithms):
```
D(μ || ⊗_p ν_p) ≥ (1/12) Σ_p δ_p − (1/6) log(6g(3H+1+Δ)/n³).
```
If a residue of A lies outside the relevant cube cosets, the left side is infinite by definition. If all sites lie inside, it measures the actual joint distribution across the primes. A cubic-span row with n³ comparable to H therefore cannot have independent cube-distributed residues at the eligible primes. Even when each individual marginal is nearly the predicted ν_p, the joint total correlation must grow to cover the deficit.

## Derivation from two elementary comparisons and one entropy input

Choose a uniformly random member a of A. Conditional on its complete residue vector, independently and uniformly lift each coordinate to a root X_p satisfying u_p X_p³+v_p=a mod p. Let λ be the law of X=(X_p). Under the uniform-product reference U on ∏F_p, the output vector has law ν=⊗ν_p, and its conditional root law is precisely the same uniform law on that output's fiber. Thus
```
D(λ || U) = D(μ || ν) = log Δ − H(λ).
```
This equality also follows immediately by writing the probability on each uniform root fiber. Take three independent copies of the sampled site and its random root vector. Proposition 4.3 of Croot–Mao–Pohoata–Sheffer–Yip applied to the normalized local weights gives
```
E ∏_p(1+m_p(X_p,Y_p,Z_p)) ≥ 2^|P| exp(−6 D(μ || ν)).
```
On the other hand, every triple of root lifts obeys the physical divisibility bound from RankResidueCubeMismatch.md. Its weight is bounded using *only* the integer output a+b+c. Expand the product and use the at most 6g ordered representations of each integer. This yields
```
E ∏_p(1+m_p(X_p,Y_p,Z_p))
 ≤ 6g(3H+1+Δ) 2^|P| exp(−Σδ_p/2) / n³.
```
Taking logarithms proves the assertion. No order or external rank labels are used.

In particular
```
Σ_p D(μ_p || ν_p) + D(μ || ⊗_p μ_p)
    ≥ (1/12)Σδ_p − O_{g,D}(1)
```
whenever H+Δ≤Dn³. The second term is the standard total correlation. For the eligible primes taken near 0.1 log n in the cited preprint, Σδ_p≫sqrt(log n)/loglog n. The estimate can also be applied to any subset of sites matching prescribed cube-residue supports, retaining its own n and H. The zero-support and low-density penalties in the displayed inequalities are explicit; a Haar-distributed row on unconstrained residues is compatible.

The external sources are Proposition 4.3 and Section 4.3 of Croot et al., arXiv:2606.17487v2, https://arxiv.org/html/2606.17487v2 .