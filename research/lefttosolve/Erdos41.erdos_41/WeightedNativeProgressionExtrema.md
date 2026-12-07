# The second extremal native graph on an arithmetic progression

Take n consecutive test sites in an arbitrary stride-d arithmetic progression, n≥2, and put K=n−1. For an ordinary B₃ row A, join two test sites when their distance belongs to D⁺(A). Write S={1≤j≤K:jd∈D⁺(A)}. Its edge count is

    W(S)= Σ_{j∈S}(K+1−j) = Σ_{t=1}^K |S∩[1,t]|.

There are two exact extremal values, uniform over every row and positive integer stride for all sufficiently large n.

1. The maximum is floor(n²/4), attained exactly on the set of all odd multiplier labels. The graph is balanced complete bipartite.
2. Subject to the occurrence of even one tested even multiplier, the maximum is floor((n²+2)/5). One maximizing set is all j≡±1 mod 5. When K mod 5 is 0, 3 or 4 the set of all j≡±2 mod 5 is the other maximizing set. These are the only possibilities.

Both sets are sum-free and hence occur on critical-diameter integer B₃ rows of diameter O(n³+dn). The second maximum has a uniform structural gap. For some absolute ε>0 and all sufficiently large n, any nonodd S with W(S)≥(1/5−ε)K² is entirely contained in one of the two displayed modulo-five pairs.

## Weighted upper estimate with a compulsory even

It suffices to work along an arbitrary sequence K→∞ of choices with an even native multiplier. Let m be min S and e the least even member. Pass to a subsequence with m/K→α, e/K→γ, and with all the normalized prefix counts |S∩[1,xK]|/K converging uniformly to a nondecreasing 1-Lipschitz function f(x) on [0,1]. This compactness follows from the piecewise-linear interpolants of the counts. The normalized W tends to the integral of f.

The preceding exact unweighted half bound gives f(x)≤x/2 for all x. Trivially f(x)≤(x−α)_+. For x>γ, the prefix contains an even, so the exact dense trichotomy DenseMultiplierMinimum.md implies

    f(x) ≤ max(2x/5, α).

Indeed if f(x)>2x/5, use a fixed β between 2/5 and f(x)/x and apply the trichotomy at radius floor(xK). It forces the minimum to be at least the prefix size minus one. Continuity extends the displayed inequality to γ when γ<1. Its endpoint at γ=1 is unnecessary below.

For x<γ there are only odd labels. The odds less than e pair under j↦e−j. At most o(K) such pairs can be jointly present: every double occupancy requires splitting the unique true e-edge at an old d-grid point, and the uniform B₃ bound on this progression is O((K+1)^(1/3)). The possible singleton at the center contributes at most one. Hence f(x)≤γ/4 for x≤γ as well.

When γ≥5α/2, the area up to γ is at most the integral of min(x/2,γ/4), namely 3γ²/16. After γ the bound is 2x/5. Altogether the area is ≤1/5−γ²/80.

When γ<5α/2 put b=min(1,5α/2). Up to b use f(x)≤min(x/2,(x−α)_+). Its area is zero for b≤α, is (b−α)²/2 for α≤b≤2α, and is b²/4−α²/2 for b≥2α. In every case with α>0 and b>0 this is strictly below b²/5, since b≤5α/2. If b<1 then f(x)≤2x/5 thereafter. Both cases prove W/K²≤1/5+o(1) for every nonodd sequence. Equality along a limit requires α=γ=0. Then f(x)≤2x/5 everywhere, so equality of integrals also requires f(x)=2x/5 identically.

## Why near equality excludes every stray residue

For any sequence with W/K²→1/5 and a native even, the preceding reasoning yields s=|S|=(2/5+o(1))K, m=o(K) and e=o(K). Use the seeded removal argument of DenseMultiplierMinimum.md to find a sum-free B⊂S of size (2/5+o(1))K containing both m and e. The small-minimum theorem of Tuan Tran then puts B entirely in one of the two residue pairs C={±a mod 5}∩[1,K], a∈{1,2}. More precisely use his Lemma 2.3 with η tending to zero slowly enough that |B|≥(2/5−η)K, η≥1/K and m≤35√η K. [Tran, On the structure of large sum-free sets of integers](https://arxiv.org/abs/1705.02584)

In particular |C∖S|=o(K). Suppose t∈S∖C. Its residue belongs to {0,±2a} mod 5, and so appears both as a sum and as a difference of residues of C. At least (K−t)/5−1 candidate pairs j,j+t lie in C in one suitable residue class. At least t/5−2 ordered candidates j,t−j similarly lie in C. Each missing label destroys at most two candidates for either test. At least one test would give Ω(K) genuine Schur links involving t. That contradicts the per-multiplier O((K+1)^(1/3)) bound, also for the output role. Thus S⊂C for all sufficiently late members of this sequence.

A contradiction sequence with lower cutoffs 1/5−1/j and K→∞ proves the assertion with an absolute ε>0; its numerical value is not established here. Taking all members of either C is allowed by the critical-diameter spectrum construction. Positive weights force inclusion of every member of a winning C. For K=5q+r, 0≤r<5, both progressions have the same weight across their first q full blocks. The final weight for C={±1} is 5q²+(2r+2)q+c_r with c_r=(0,1,2,3,5). For C={±2} the weight is smaller by one exactly for r=1,2. The larger expression equals floor(((K+1)²+2)/5), hence the exact second maximum and its equality cases. On the odd-only alternative the largest graph includes every odd distance and has floor(n²/4) edges, strictly larger for large n.

## Dense subsets of the test progression

There is an absolute c>0 such that after deleting at most cn arbitrary test positions the two respective exact maxima are still determined only by counts in modular classes. Write X for the retained indices, x_r=|{j∈X:j≡r mod 5}|. The unrestricted maximum is |X_even||X_odd|, and the maximum under the requirement of some native even tested class is

    max_{a=1,2} Σ_{r mod 5} x_r x_(r+a).

Each modular extremizer occurs and has an actual even edge on a dense retained X. Deleting the positions changes the weight of each candidate by at most cn². The two full modular graphs each have n²/5+O(1) edges, whereas every nonodd spectrum outside them is below (1/5−ε)K² when n is large. For small enough c this leaves the same two candidates at the second level. The first level follows using its larger fixed gap. The formulas count the edges of the full bipartite or five-cycle blow-up over the retained sites, which attains the maximum within its type. The similarly weighted statement holds if the pair weights of the original progression are perturbed by a total of at most cn² with nonnegative final weights.

These are all-source constraints involving true integer differences. They do not assume that the progression itself is contained in the old row.