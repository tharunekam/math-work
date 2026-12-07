# A positive fraction of the independent witness must be replaced

Let c>0 and sample the set A in [local-window-energy.md](local-window-energy.md). Almost surely, simultaneously for every set B whose ordered counts satisfy r_B(n)∼c log n,

    limsup_{x→∞} |(A∖B)∩[0,x]| / sqrt(x log x) ≥ ε_c > 0.                (1)

The constant can depend on c alone. Since almost surely |A∩[0,x]| is of order sqrt(x log x), (1) excludes repairing the witness by deleting a zero relative proportion and making arbitrarily many additions. The conclusion is conditional on B being a solution, and gives no obstruction to the existence of unrelated solutions.

Choose fixed u>1 sufficiently close to one that I_c(u)<1/2, with the rate function in [random-excursion-spectrum.md](random-excursion-spectrum.md). On a dyadic range N≤n<2N use that note's truncated count W_n, k=floor((cu/2)log N), spikes S_N={n:W_n=k}, and h=N^(−I_c(u))/sqrt(log N). Eventually almost surely |S_N|≥a_c Nh for a constant a_c>0.

Let P_N=Σ_{J≤i≤2N}p_i, of order sqrt(N log N). For each a∈[J,2N] put D_a=Σ X_b over b≥J, b≠a, a+b∈S_N. D_a is the number of incident spike pairs when a is selected. We claim

    E Σ_a X_a D_a² ≤ C_c(P_N² h + P_N³ h²) ≤ C'_c P_N³ h².             (2)

For the terms with the same partner twice, force X_a=X_b=1. The conditional spike probability is O_c(h). For two different partners b,b', force all three vertices; the two targets a+b and a+b' are distinct, and the conditional probability of both spikes is O_c(h²). To see the stated bounds, remove from each matching all edges touching any of the forced vertices. At most three edges are removed from each matching. The remaining counts are independent of the forced bits; occurrence of the full spike event requires each residual count to lie between k−3 and k. The uniform one- and two-target estimates in the spectrum proof apply, including after these edge deletions. Multiplying by p_a p_b or p_a p_b p_{b'} and summing gives (2). The last inequality uses P_N h→∞, which is why u was chosen with I_c(u)<1/2.

Take a deterministic subsequence of dyadic N so sparse that the next J exceeds 2N at every step. The statistics in (2) depend on independent disjoint bands of Bernoulli bits along that subsequence. Markov gives probability at least one half that Σ X_aD_a²≤2C'_cP_N³h². Independent Borel–Cantelli yields infinitely many of these good scales, simultaneously with the eventually valid spike count. The scale choices are independent of B.

At all sufficiently large scales for any particular B as in (1), r_B(n)≤c(1+(u−1)/2)log N throughout [N,2N), after increasing the threshold for the harmless bounded log(n/N) difference (or first use any fixed coefficient strictly between 1 and (1+u)/2). At a spike A already supplies 2k ordered pairs all of whose endpoints lie in [J,2N]. At least a constant times log N of these ordered pairs must disappear. Adding elements cannot remove them. Every disappeared unordered pair has a deleted endpoint a, and is counted by its incident D_a. Thus

    2 Σ_{a∈A∖B, J≤a≤2N} D_a ≥ b_c Nh log N.

Cauchy–Schwarz, using (2) on the infinite good subsequence, gives at least b'_c N² h² log² N/(P_N³h²) ≥ b''_c sqrt(N log N) deleted elements in this band. This proves (1). For the size of A, the expectation up to x is of order sqrt(x log x); a Chernoff bound on dyadic x and monotonicity give the corresponding almost sure upper and lower bounds. There is no countability restriction on the competing B because the probability-one events above were chosen before B.
