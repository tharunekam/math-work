# A prime count for long arithmetic progressions

Write h(n) for the least number of consecutive slots sufficient to match all primes through n, uniformly over translates. Let K_k(n) be the least size of an integer set containing a k-term progression of each difference 1,…,n. The deterministic alignment from PrimeTransfer.md gives the finite estimate

    K_k(n) ≥ #{p≤n prime with kp≥2h(n)}.

Put H=h(n) and reduce a progression set A modulo H. For each prime p in the displayed count, let a be the representative of its progression start between 0 and H−1. Set t₀=ceil((H−a)/p) and u=a+t₀p−H. Then 0≤u<p. CRT chooses an initial integer z with p dividing z+u for all these primes. Any slot z+y matched to p has 0≤y<H and y=u+jp for some j≥0. Its progression index satisfies (t₀+j)p=H−a+y<2H≤kp. Thus y mod H belongs to A mod H. The distinct slots have distinct residues modulo H, proving the count.

In particular K_{ceil(4h(n)/n)}(n)≥π(n)−π(n/2). If h(n)=n^{1+o(1)}, then for every fixed η>0 the choice k=ceil(n^η) has 2h(n)/k=n^{1−η+o(1)}=o(n). The prime number theorem gives K_k(n)≥(1−o(1))π(n).

Chen and Korsky prove h(n)≪n^{4/3}/(log n)^{1/3}. Inserting this unconditional estimate gives

    K_k(n) ≥ (1−o(1))π(n) whenever k/(n/log n)^(1/3) → ∞.

This includes k=ceil(n^{1/3}). At k≥C(n/log n)^{1/3}, a sufficiently large absolute C ensures 2h(n)/k≤n/2, which already gives K_k(n)≫n/log n. The mild arithmetic Kakeya conjecture requires K_{ceil(n^η)}(n)≥n^{1−o(1)} for every fixed positive η.

Chen and Korsky, Improved Bounds for Distinct Multiples in Intervals, Theorem 1.2. https://arxiv.org/html/2607.26450v2.

## Uniform lower bound

Monotonicity in the direction range extends the argument to every n,k≥2:

    K_k(n) ≫ min{k³, n/log(2n)}.

For large k put m=min(n, floor(c k³log(2k))), with c a sufficiently small positive absolute constant. The published prime upper bound implies 4h(m)/m≤k for large m, since m/log m is eventually increasing and k³log(2k)/log(k³log(2k)) is comparable with k³. Thus K_k(n)≥K_k(m)≥π(m)−π(m/2)≫m/log m. For m=n this is the required n/log(2n) bound. Otherwise m/log m≫k³. The bounded parameter cases follow by reducing the absolute implied constant.
