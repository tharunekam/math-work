# The change in the gap distribution in one primorial step

Let q be the next prime after those dividing P, set m=φ(P), and set μ=P/m. Let T_P(t) denote the fraction of old gaps g_i strictly greater than tμ. Let U_q(t) denote the fraction of new gaps greater than the same physical threshold tμ. The old and new periods have m and (q−1)m gaps, respectively.

## Exact coupling at each left endpoint

Each of the m old left endpoints has exactly q−1 surviving lifts in the new period. All of their new gaps are at least the old gap g_i. If q divides g_i, every surviving copy keeps the old gap. Otherwise the unique translate where the right endpoint is removed also retains the left endpoint and has an enlarged gap. Thus there are q−2 identical old widths and one distinguished width g_i+d_i in each row, with d_i≥0 and d_i=0 exactly in the first case. Normalized counts give the exact threshold identity

```
(q−1)(U_q(t)−T_P(t)) = (1/m) # {i : g_i ≤ tμ < g_i+d_i}.
```

In particular U_q(t)≥T_P(t) for every threshold, with discrepancy at most 1/(q−1). This finite identity and both inequalities have a Lean proof in RootedLift.lean for every family of rows of this form. Uniform selection of a surviving copy couples the old and new empirical laws in the usual order, h≥g. Its expected displacement is the difference of their means μ′−μ=μ/(q−1). Any coupling has expected absolute displacement at least the absolute mean difference. Consequently the Wasserstein-1 distance of the unscaled empirical laws is exactly μ/(q−1).

## Sharp first-order tail change

Write J_P(t)=Pr(g_i+g_(i+1)>tμ) with i uniform, B=#{i : q divides g_i}, and K for the number of runs of at least two deletions. The finite signed-count defect in EventError.lean and the block identity in rare-closure-distribution.md give

```
sup_t |(q−1)(U_q(t)−T_P(t)) − [J_P(t)−T_P(t)]| ≤ 2B/m.
```

The elementary rare-closure bound B/m ≪ q^(−1/2) suffices here. Along primorials, φ(P)/P tends to zero by Euler's product. For any fixed r, the r successive normalized gaps at a uniform old start tend jointly to independent standard exponential variables. The full-period specialization of Theorem 1.1 of Cobeli, Vâjâitu and Zaharescu gives the required assertion for r=2. Any discrepancy from omitting the last pair in their linear ordered sample is O(1/m). The normalized old gap therefore tends to Exp(1), and the normalized sum of two successive gaps tends to Gamma(2,1). The limit distributions are continuous, so convergence of the distribution functions is uniform on the real line. Their tails on t≥0 equal e^(−t) and (1+t)e^(−t). It follows that

```
sup_(t≥0) |(q−1)(U_q(t)−T_P(t)) − t e^(−t)| → 0.
```

As the maximum of t e^(−t) is 1/e, the Kolmogorov distance of the two unscaled consecutive-wheel gap distributions is asymptotic to 1/[e(q−1)]. The threshold parameter uses the same old mean for both distributions. Changing the two scalings separately moves threshold locations on a discrete lattice and does not follow from this estimate. [Cobeli, Vâjâitu and Zaharescu, Proc. Edinburgh Math. Soc. 46 (2003), Theorem 1.1](https://doi.org/10.1017/S0013091501000724)

## Which gaps widen?

Among old indices with q not dividing g_i, each gives one enlarged lift. Whenever q also fails to divide g_(i+1), the enlargement adds exactly the next old gap. Conditioning on q not dividing g_i changes the uniform index law by total variation B/m. Among those eligible indices, the fraction for which q divides the next old gap is at most B/(m−B). Thus, provided B<m, the joint empirical law of (old gap, added width) among the widened lifts differs from the old consecutive-gap pair law by at most B/m+B/(m−B) in total variation.

After division by μ, the old and added widths of a random widened lift therefore tend jointly to independent Exp(1) variables (X,Y). The limiting fraction of old width in the enlarged gap, X/(X+Y), is uniform on [0,1]. Its limiting total width X+Y is Gamma(2,1) and is independent of the fraction. These are conclusions for widened lifts sampled uniformly. The enumerated 73# maximizers instead all have the exceptional three-component structure.

## Fixed normalized moments

For s≥1 fixed, let A_s(P)=m^(−1) Σ (g_i/μ)^s. The Montgomery–Vaughan estimates at larger fixed orders supply uniform integrability for both (g_i/μ)^s and ((g_i+g_(i+1))/μ)^s. Their means tend to Γ(s+1) and Γ(s+2), respectively. The normalized rare-closure bound at order s gives

```
A_s(Pq) = (1−1/q)^s [A_s(P) +
  (E[((g_i+g_(i+1))/μ)^s]−A_s(P))/(q−1) + O_(A,s)(q^(−A))].
```

Subtracting A_s(P), multiplying by q, and taking the limit gives Γ(s+2)−(s+1)Γ(s+1)=0. Thus q(A_s(Pq)−A_s(P))→0. The fixed-order estimate supplies neither a new upper bound on the maximal gap nor a growth comparison for Y(x). [Montgomery and Vaughan, Ann. Math. 123 (1986)](https://annals.math.princeton.edu/1986/123-2/p04)

## Limitation of outside endpoint congruences

For any even proposed span g in a wheel containing 2 and 3, residue compatibility of the two endpoints alone allows points within four units immediately outside both endpoints. When g is 1 modulo 3, the pattern (−2,0,g,g+2) misses at least one class modulo 3. For g congruent to 0 use (−2,0,g,g+4), and for g congruent to 2 use (−4,0,g,g+4). All offsets are even. Each pattern has only four points, so it misses at least one class for every prime p≥5. The Chinese remainder theorem selects a translate where all four numbers are P-units. Furthermore the first pattern occupies every residue modulo 3 whenever g is 0 or 2 modulo 3, so both exterior distances cannot then equal 2. This computes exactly the minimum possible larger exterior-neighbor distance for fixed unconstrained unit endpoints: it is 2 in the first case and 4 in the other two. Requiring that the interior contain no units is an additional condition that this argument does not address.

More generally, for any fixed k one can prescribe k exterior unit points on each side by using the offsets −jD and g+jD (1≤j≤k), with 0,g and D the product of all primes through 2k+2. Every small prime sees only the two endpoint classes. Each larger prime exceeds the total number of prescribed points, hence again misses a class. This gives no growing lower bound from unconstrained endpoint residue compatibility.

For the underlying recursion on cycles of gaps and its special behavior around span 2q, see Holt's fixed-span analysis. The calculations here use the explicit all-length block defect when aggregating event and moment counts. [Holt, Models for gaps g=2p₁ (2023)](https://arxiv.org/abs/2309.16833)
