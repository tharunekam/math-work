# Uniform asymptotics at every divergent multiplicity in every large cyclic group

Use the mixed-width cyclic estimate (2) of cyclic-and-integer-windows.md and the character-pattern lemma of tagged-parabolas.md. This note makes no claim of priority.

**Theorem.** Let F(m) be any real function with 1≤F(m)≤m and F(m)→∞ as the integer m→∞. For each sufficiently large m there is a set S_m⊂Z/mZ with

    max_{g∈Z/mZ} |r_{S_m}(g)/F(m)−1| → 0.                       (3)

Here r counts ordered pairs, includes the diagonal, and includes every group element as a possible target. In particular F(m)=log m gives the exact logarithmic target for all cyclic group orders.

Put k=floor(min(F(m),log m)^(1/4)), so k→∞, and U=√m/k. By Bertrand’s postulate choose a prime p in [U/3,U] for all sufficiently large m: take an integer in [U/2−1,U/2] and a prime strictly between it and its double. Write M=kp² and Q=m/M. Then k≤Q≤9k, p>k, and k=o(log p), so the character-pattern lemma applies. Choose the integer L=floor(p√(F(m)/m)). We have

    floor(√F(m)/(3k)) ≤ L ≤ p,
    √F(m)/k ≥ F(m)^(1/4).

In particular L→∞. Width L=p is also permitted in (2): all p shifts are distinct and the same telescoping proof applies (alternatively, D_p is the whole group). The cyclic set D=D_L⊂Z/MZ of (2) consequently satisfies r_D(x)=kL²(1+o(1)) uniformly in x; the explicit relative error is at most 2E/k+4/L.

Define S_m to consist of the residues with least representatives x∈[0,m) for which x modulo M belongs to D. Fix target n∈[0,m). The interval 0≤x≤n contributes the periodic sequence 1_D(x)1_D(n−x), and n<x<m contributes the periodic sequence 1_D(x)1_D(n+m−x). Each sequence is periodic of period M. Any length-M segment has total r_D(n mod M) or r_D((n+m) mod M), respectively. A residual segment of length <M has total between 0 and that full-period total. If sums over each segment are replaced by its length divided by M times the respective full-period total, the absolute error is at most 2 max r_D. The two lengths add to m. Uniformly in n this gives

    r_{S_m}(n) = Q k L² (1 + O(E/k+1/L+1/Q)).

Finally QkL²=(m/p²)L²=F(m)(1+o(1)), since L is the integer part of p√(F(m)/m) and tends to infinity. This proves (3), with no constraint on the factorization of m or the rate at which F diverges. The statement is about one finite set for each m; the sets are allowed to differ.

The use of finite groups for bounded representation bases predates these notes: S. V. Konyagin and V. F. Lev, The Erdős–Turán problem in infinite groups, summarize I. Ruzsa’s work on cyclic groups on pp. 1–2. https://math.haifa.ac.il/seva/Papers/ErTur.pdf
