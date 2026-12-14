# Uniform nondividing-product obstruction without core-loss penalties

Classification: RESEARCH_ONLY. Follow-on to the residue-matched C4-free theorem.

Let m=|A|≤n=|B|. Both colors lie in an Eisenstein disk of radius R and satisfy arbitrary affine ternary singleton masks at distinct selected split primes. At actual label L define Q(L) as the product of the selected primes not dividing L.

For Q>1 the fixed-label graph is C4-free and its residue cells modulo Q are matched. Any two distinct points in a cell differ by Q times a nonzero Eisenstein integer, so their distance is at least Q. Disjoint open disks of radius Q/2 about these points fit in the enlarged disk radius R+Q/2. Hence each B cell has cardinality at most (1+2R/Q)^2.

If a cell pair has sizes a,b and E actual edges, double-count pairs of A vertices with a common B neighbor, using C4-freeness. Cauchy gives E²/b−E≤a(a−1)≤a². Thus E≤b+a sqrt(b): if E>b+a sqrt(b), then E(E−b)>b a², contradiction. Sum over the partial matching of cells, with no core-overlap or independence requirement:
  E_L ≤ n + m(1+2R/Q(L)).
This is an actual scalar-label edge multiplicity bound, not a local residue palette estimate. It remains valid when either color has arbitrarily large core loss.

For any threshold q>1, let E_good count the mixed edges whose actual norm is coprime to a product Q(L)≥q (equivalently use the complete split-residue support at each pair). These labels have multiplicity at most n+m(1+2R/q). If E_good≥δmn, then
  K ≥ δ mn / [n + m(1+2R/q)] = δ n / [n/m+1+2R/q].
For m=floor(n/H), fixed H≥1, n≥2H, n/m≤2H. If δ is uniformly positive and R/q≤C sqrt(log n), with δ,C independent of H, then for n sufficiently large depending on H:
  K ≥ δ n / [(1+2C) sqrt(log n)]
using 2H+1≤sqrt(log n). This excludes the accuracy-dependent epsilon/H certificate in this conditional regime even with unbounded core losses. It is not a universal obstruction: if almost all labels have small nondividing product, the hypothesis fails.

An exact integer implementation uses T=ceil(ceil(sqrt(R²))/Q), giving E_L≤n+m(1+2T). It also clips by the ordinary Euclidean at-most-two-common-neighbor estimate E≤n+m ceil(sqrt(2n)) and by mn, and sums ceiling lower bounds over the disjoint Q-support groups. The Q=1 group uses the ordinary estimate. Threshold bounds count only the groups with T at most the threshold, no actual scalar label counts are used in the certificate. Exact BigInt checks of every label and full mixed edge separately compare these bounds. Diagnostic δ as a printed decimal is not a proof input.

The census includes 48 inherited separated-prime configurations, 6 single-shell antipodal configurations and 36 mixed-shell starts/finals. Source and results preserve all comparisons. The baseline here is the ordinary two-common-neighbor support-group certificate, not every previous geometric bound. All finite experiments remain research-only.

The mixed-shell search forces equal numbers of representatives on h=2,4,8 radial shells, using multipliers 1,...,h on norm-P base directions. A=-B makes each cross-distance a sum norm. It tests shared-angle and independently sampled shell starts with identical 2000-proposal budgets, and all mixed shells are counted. In one 32+32 h=2 case, K=163 versus the prior single-shell K=169, using a larger radius; actual local shell-pair palettes 52,59,54 with overlap savings 2. All selected primes active with exactly half the mixed edges divisible at each. The other eight scopes do not outperform their single-shell comparison. Most cross-shell overlaps are small, and maximal pinned palettes remain close to n. No fixed positive-proportion asymptotic certificate follows. Search parameters and controls were worker-selected.

Review: the Cauchy estimate is used on B-degrees (pairs of A vertices), so the b+a sqrt(b) direction is correct; sum over partial matching, not arbitrary many-to-many pairs. The floor in n/H and constants are explicit. The root remains open.
