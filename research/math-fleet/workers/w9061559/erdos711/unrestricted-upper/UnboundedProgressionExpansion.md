# Progressions with unbounded and modular starts

Let A⊂ℤ be finite and let D⊆{1,...,n} be such that A contains a length-k progression with positive difference d for every d∈D. For integers k≥4 there is an absolute constant C such that

    |D| ≤ C |A| [ √n/k^(3/2) + n^(1/3)/k ].                    (1)

In particular every family of integer progressions of length at least C' n^(1/3), with distinct positive step sizes at most n, admits a choice of one distinct site per progression. The starting points can be chosen independently and can lie arbitrarily far apart. The same assertion holds for a sufficiently large single cyclic modulus depending on n, with the same order of growth in k, as described below.

Work first with even L≤k, L≥4, at one dyadic scale X, and write m=|D∩(X/2,X]|, s=|A|. Empty bands can be omitted. Set M=XL. Reduce the initial point of every row modulo M into [0,M). Lift its next L−1 points by taking ordinary integer steps. Every lifted point is in [0,2M) and is congruent to a site of A modulo M. Consequently the lifted union has at most 2s points. This construction uses a different common modulus for the proof at each scale and handles arbitrarily separated components. No independence of residues is required.

Repeat the local proof in UniformFourThirds.md on this folded family. Its span is now H=2XL, so in the complementary-divisor count k'≤4L; fixed absolute constants, including the absorption of the +1 in the second endpoint sum, change by at most fixed factors. Write s' for the actual folded union size and set r=m/s'. The true two-site bound Σ r(u,w)²≪mL² A₀ from that proof, where A₀=m^(−1)Σ_e σ₋₁(e), is still independent of s'. Keep sites of degree at least mL/(K s'), so low-site incidences still total ≤mL/K. If mL/(Ks')<2, we directly have r≤2K/L, which implies the desired per-band bound. Otherwise the endpoint pruning and true-fibre argument give

    (m²/s') L³ ≪ A₀ E(V).

The diagonal in E(V) is at most m s'. Both endpoint averagings now cost K s'/(mL), giving

    E(V) ≪ m s' + (s'/m)² Σ_{e,f∈D∩(X/2,X]} B(e,f).

By the same fixed moments as in UniformFourThirds.md, A₀≪(X/m)^(1/2), and the last sum of B is ≪m²(X/m)^(1/2). Hence

    L³ ≪ (Xm)^(1/2) r^(−2) + X r^(−3)
       ≤ X[r^(−2)+r^(−3)].

At least one of the right-hand terms is ≥a fixed multiple of L³, which gives r≪√X/L^(3/2)+X^(1/3)/L. The condition L below a fixed absolute constant is harmless: repeat the sparse-degree case if necessary, or use the same parity-triple estimate for even L≥4 (the lower constant is uniform). Since s'≤2s, summing over dyadic X≤2n proves (1). The two geometric sums have no logarithmic loss. Odd k≥5 uses L=k−1.

For the selection consequence apply (1) to the union of any subfamily. If k≥C' n^(1/3), both terms on the right have sum ≤1/C when C' is sufficiently large. Hall's theorem applies. One can also express (1) for the all-directions arithmetic Kakeya number K_k(n): it gives K_k(n)≫min(√n k^(3/2), n^(2/3) k). This quantitative statement follows from the proof here; the full near-linear matching conjecture does not follow.

To pass to the registry's modular predicate at integer b≥1, any hypothetical violating residue set at p has s≤floor((n−1)/b). If p>ns, some gap around the circle of p residues is longer than n. Cutting there lifts every chosen progression of steps at most n to ordinary integers, without changing any of its sites or the total occupied count. Thus the integer expansion transfers to every p>max(n,n floor((n−1)/b)). In particular b=1 and k=ceil(C'n^(1/3)) work simultaneously in the registered modular expansion inequality itself. This establishes that inequality with budget (nkb+1)^j≤n^(j+1) for j=1 and j=2 for large n. The coefficient in k prevents a conclusion at j=3 from this estimate; higher budgets remain open. See also ../kakeya/FiniteModulus.md.

Verification is a written corollary of the independently audited local proof. No Lean or registry verdict on this global theorem is asserted.

A related folding argument, which keeps a constant fraction of each progression, appears in Ben Green and Imre Z. Ruzsa, *On the arithmetic Kakeya conjecture of Katz and Tao*, §3 immediately before (3.1), https://doi.org/10.1007/s10998-018-0270-z. The two-layer choice above retains all L terms by allowing up to two representatives per reduced site.

The global integer inequality also extends to k=2,3 after increasing its absolute constant, because |D|≤min(n, |A|(|A|−1)/2)≤|A|√n. The displayed statement for k≥4 is the range used in the folding argument.
