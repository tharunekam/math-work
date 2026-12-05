# Rare simultaneous deletions in the distribution of wheel gaps

Let m=φ(P), μ=P/m, and write g_i for the cyclic gaps between consecutive P-units. Adjoin an odd prime q coprime to the even squarefree P. In the q translates of one old period each old vertex is deleted exactly once. Each adjacent pair of old vertices is deleted together exactly once if q divides the intervening gap, and zero times otherwise. Put B=#{i : q divides g_i}. In the decomposition of the new period into surviving endpoints and runs of deleted old vertices, B is exactly the sum of ℓ−1 over runs of length ℓ≥2. In particular, their number K is at most B.

## Total variation

Write ν for the new empirical law of unnormalized lengths, and write L(g_i) and L(g_i+g_{i+1}) for the indicated laws with i uniform among the m indices. If the q copies of the old wheel each underwent only independent single-vertex joins, the signed count of gap lengths would be

```
(q−2) Σ_i δ_(g_i) + Σ_i δ_(g_i+g_(i+1)).
```

The identity comes from starting with q old copies and adding one replacement of a pair by its sum for each deleted vertex. For a run of ℓ≥2 deleted vertices, denote the ℓ+1 component lengths by a_0,…,a_ℓ. The exact count minus the expression above, on that block, is

```
δ_(a_0+…+a_ℓ) + Σ_(j=1)^(ℓ−1) δ_(a_j) − Σ_(j=0)^(ℓ−1) δ_(a_j+a_(j+1)).
```

Its positive and negative parts each have mass at most ℓ. Summation and normalization by m′=(q−1)m prove

```
sup_A |ν(A) − [(q−2)L(g_i)(A) + L(g_i+g_(i+1))(A)]/(q−1)|
  ≤ (B+K)/m′ ≤ 2B/m′.
```

This holds for every set of gap lengths, including q-dependent thresholds. A probability of order 1/m′ can therefore matter to an individual maximum even when the error is smaller than every fixed power of 1/q.

## Moment control

For an ordered primorial step, every old gap divisible by q is at least 2q. The Montgomery–Vaughan bound on cyclic gap moments asserts, for every fixed γ≥1, that Σ_i g_i^γ ≤ C_γ m μ^γ, uniformly in the period. Hence B/m ≤ C_γ(μ/(2q))^γ. The elementary argument in RareClosures.lean and its accompanying notes gives μ ≤ 2√(q−2), so B/m = O_A(q^(−A)) for every fixed A>0. The constants can depend on A. The applicability of the analytic input is stated in the authors' article and in Montgomery's review, page 8, with the 1/φ normalization visible in its typeset equation. [Montgomery and Vaughan, Ann. Math. 123 (1986)](https://annals.math.princeton.edu/1986/123-2/p04) · [Montgomery, The combinatorics of moment calculations, p. 8](https://hrj.episciences.org/168/pdf)

For F(x)=x^s, s≥1, the block's signed error is nonnegative because F(t+a)−F(t) increases with t for a≥0. For an explicit induction, adding a final term c to the block increases the error by F(S+c)−F(S)−F(a+c)+F(a), with S the preceding entire sum and a its last component. This expression is nonnegative. The block error is bounded above by F(Σa_j), since the negative pair-sum terms dominate the positive interior terms. Thus each raw power sum differs from its single-deletion expression by at most the sum of h^s over the K exceptional new gaps h. With μ′=Pq/m′, Cauchy–Schwarz and Montgomery–Vaughan for 2s imply

```
0 ≤ [Σ_new h^s − (q−2)Σ_i g_i^s − Σ_i (g_i+g_(i+1))^s] / [m′ (μ′)^s]
  ≤ √[ (K/m′) · Σ_new h^(2s)/(m′ (μ′)^(2s)) ]
  = O_(A,s)(q^(−A)).
```

For s=2 this supplies the error term for the parent's adjacent-product recurrence. Fixed normalized moments also have known limits. With both sampling intervals equal to the full period, the joint theorem for consecutive gaps gives independent standard exponential limits along primorials. The moment bound at order four yields uniform integrability for both the square of one normalized gap and the product of two consecutive normalized gaps. Their limiting means are therefore 2 and 1 respectively. These averaged facts leave the maximal-gap order in Erdős 687(i) open. [Cobeli, Vâjâitu and Zaharescu, Theorem 1.1](https://doi.org/10.1017/S0013091501000724)

The finite combinatorial identities above follow from the exact wheel census. The Montgomery–Vaughan estimate, its asymptotic consequences, and the independent exponential limit are written mathematical arguments using published theorems. The linked Lean modules cover the earlier elementary finite results.
