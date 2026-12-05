# Critical-size extremizers on the largest-shift open step

For every fixed real τ with 3/2<τ<2 there are finite integer B₃ sets split into three colors of the same size m→∞, of largest individual diameter D, and positive integers t outside A−A such that

    t/D → τ,        B(t) = 3m²/4,        liminf m³/D > 0.

Here B(t) counts translates of colored triple sums sharing a vertex. Thus the sharp constant on this whole open step from MacroscopicShiftStaircase.md survives the critical cubic-size restriction. CriticalSharedShiftDeficit.md precludes such saturation at the upper endpoint τ=2. These finite extremizers do not give a nested sequence of infinite prefixes.

## Many disjoint records inside a cubic-size B₃ seed

For each prime p>3 and integer x in [0,p−1], let U consist of the p integers

    x + (3p)(x² mod p) + (3p)²(x³ mod p).

Its diameter D₀ is at most 10p³ for sufficiently large p. Equality of three-term integer sums gives equality of each of the three digit sums, since no digit sum reaches 3p. Reducing modulo p gives equal first, second and third power sums. Newton's identities, with 2 and 3 invertible, identify the monic cubics having the three field elements as roots with multiplicity. Thus the triples agree as multisets. In particular U is B₃ and, by padding, B₂.

Every four-element subset admits three partitions into two unordered pairs, with unequal pair sums. Orient the greater pair positively. The positive differences lie in [1,2D₀]. Hence some t₀ has at least 3C(p,4)/(2D₀) such four-distinct records, which is at least c p for an absolute c>0 and all sufficiently large p. At fixed t₀, positive endpoints of distinct records are disjoint and so are negative endpoints: subtract two record equations sharing a positive vertex and use B₃ to identify the remaining triple multisets; avoidance of each record's own opposite side forces the positive pairs to agree, and then the negative pairs. Reverse signs for negative endpoints. A record therefore meets at most four other records. Greedy selection gives ≥c p/5 mutually vertex-disjoint records. Retain 3M of them with M bounded below by a positive constant times p.

Split the records equally among the directed color pairs (1,2),(2,3),(3,1). In a record, assign one positive and one negative endpoint to its first color, and the other endpoints to its second color (the choices of ordering are arbitrary). There are four roles, core negative, core positive, auxiliary negative, auxiliary positive. The low values of all retained vertices are their original distinct members of U. Each color receives m=4M vertices and includes all four roles.

## Four-level lifting and tuning the actual diameter

Write β=τ−1, so 1/2<β<1. Consider the four real levels 0,1,λ,λ+β. Choose λ in (0,1−β) so that no nonzero signed difference of two three-element multisets of these four *roles* has vanishing level sum. To justify the choice, write n₀,n₁,n₂,n₃ for the coefficient differences. Their sum is zero and the sum of the positive coefficients is at most three. The level sum equals

    n₁ + βn₃ + λ(n₂+n₃).

When n₂+n₃≠0 this excludes one λ, and only finitely many vectors occur. Otherwise n₀=−n₁, n₂=−n₃ and |n₁|+|n₃|≤3. No nonzero integer pair with that bound solves n₁+βn₃=0 when 1/2<β<1. All the level sums of nonzero admissible vectors therefore have absolute value at least some γ(τ,λ)>0.

Assign integer lifts 0,V,L,L+W to the four roles, respectively. Choose V=C D₀ for an integer C large enough depending only on τ and λ, and let L be a nearest integer to λV. Define

    d = max over colors i of
        [largest low value of a core-positive vertex in i
         − smallest low value of a core-negative vertex in i].

Thus |d|≤D₀, and d is determined before lifting. Let W be a nearest integer to βV+τd−t₀. Then W=βV+O(D₀), where the absolute implied constant may be taken as five, and L=λV+O(1). The four ordered levels have minimum 0, maximum V, and intermediate levels L,L+W separated from both extremes by more than D₀ for large C. Consequently the diameter after lifting is exactly D=V+d, and

    |t₀+V+W − τD| ≤ 1/2.

For any admissible nonzero role coefficient vector, its lifted sum has absolute value at least γV−O(D₀), exceeding 3D₀ if C is sufficiently large. Indeed the rounding contributes at most one to |L−λV| and the tuning contributes at most five times D₀ to |W−βV|, with each coefficient bounded by three (their pair-sums by six). An equality of two three-term sums has low-part difference of absolute value at most 3D₀. It therefore has zero role coefficient vector. Its lifts cancel exactly and B₃ of the low values identifies the triples. The lifted vertices are distinct for the same reason or directly from their four separated levels.

Set t=t₀+V+W. This exceeds the span of all vertices, which is at most V+D₀, once C is large, so t is outside A−A. Every selected record still has displacement t. Its four vertices are disjoint from those of every other selected record. Eventually 3D/2<t<2D, since t/D tends to τ and D→∞. There are 3M records and 12M vertices. The one-node-component bound of MacroscopicShiftStaircase.md allows at most 12M/4=3M records, so these are all of them. Each record admits the m shared vertices in the third color, giving B(t)=3Mm=3m²/4. Finally D≤(C+1)D₀=O_τ(p³), whereas m is bounded below by a positive constant times p, proving the critical-size assertion.

The companion verify_critical_first_step.mjs explicitly extracts pair records from five prime seeds, checks the four-level separation for each choice of target ratio, and enumerates all three-term sums and translated colored triples of the lifted sets.
