# Genuine disjoint prime representations in every short subinterval of almost every prime-square shell

Fix 5/13 < θ ≤ 2/5 and η>0. For all but O(M^(2−13θ/5+o(1))) integers m in [M,2M], the following holds in the original Sun square shell (m²,(m+1)²). Every subinterval I of length at least C M^(2θ) contains, in each prescribed parity, at least c|I| different integers n which each have at least c log M representations

    n = p + F_s + F_t².

All primes p in one such family are distinct and belong to the same interval I as n. They lie within M^η of n. The ordinary indices are distinct, the squared indices are distinct, and the two sets of indices are disjoint. In every representation s,t≥2 and at least one of the two Fibonacci numbers is odd. Constants may depend on θ and η. The exception estimate counts all bad integer roots, so the proportion of bad *prime* roots also tends to zero with a power saving.

For example, every window of length C M^(39/50) in such a shell works with O(M^(493/500+o(1))) exceptional roots. Window exponent 4/5 gives exceptional exponent 24/25. More generally the window exponent may be taken arbitrarily close to 10/13 from above. The assertion is uniform across every position in the shell after removing a single set of roots. It yields actual prime representations of a positive proportion of the integers of each parity in every window. It does not assert a representation of every specified m²+F_i+F_j².

## A rationally checked exceptional-set estimate

Write N=M². Let E(X,θ) consist of real x in [X,2X] at which the von Mangoldt sum on (x,x+x^θ] differs from x^θ by at least x^θ/2. Theorem 1.2 of Ayla Gafni and Terence Tao, *On the number of exceptional intervals to the prime number theorem in short intervals*, gives an upper bound on the measure exponent μ(θ). For any ε>0 one takes the supremum of

    U(σ) = (1−θ)(1−σ) A(σ)+2σ−1

over zero-density exponents with A(σ)≥1/(1−θ)−ε, then takes the infimum over ε. In this notation |E(X,θ)|≤X^(μ(θ)+o(1)). Throughout 5/13≤θ≤2/5 we obtain the explicit bound

    μ(θ) ≤ σ* = 1−3θ/10.

Here are the details. Table 1 of the paper gives A(σ)≤30/13 throughout 1/2≤σ<1. The contribution from σ≤1/2 is at most 1−θ by equation (1.9). Up to σ=4/5 use 30/13, for which U is increasing in σ. On [4/5,7/8] use A≤3/(2σ). The resulting U is convex in σ, so its maximum occurs at an endpoint. On [7/8,279/314) use A≤3/(10σ−7). The threshold on A restricts this range to σ≤σ*+O(ε). Again the resulting U is convex: (1−σ)/(10σ−7) has positive second derivative. At σ*, A's upper bound equals 1/(1−θ) exactly and U=σ*. The endpoint σ=7/8 agrees with the previous interval. The three other upper bounds to check are U at 4/5 with A=30/13, 4/5 with A=15/8, and 7/8 with A=12/7. Each is at most σ* throughout our θ range. Each difference is affine in θ, so it suffices to check the two rational endpoints. Those inequalities and all remaining endpoint ratios are reproduced by exceptional-interval-exponents.js.

For clarity, none of the large-σ rows has been dropped on the basis of smoothness of A. From 279/314 through 23/24 the six successive Table 1 bounds are decreasing individually on their intervals and have left endpoint values 1884/1229, 3/2, 17/12, 5/4, 3016/2579 and 1816/1607. All are strictly below 13/8, the least possible threshold 1/(1−θ) here. Beyond 23/24 the authors explicitly observe in Section 3 that the threshold for θ=2/15+Δ already excludes this range for sufficiently small fixed Δ>0. Our threshold is strictly larger. All strict exclusions persist at small ε; letting ε decrease to zero proves the bound.

## One exceptional-set cost for an entire shell

Set H=N^θ. Call an interval J of length 16H in [N,5N] sparse if it contains fewer than H/(100 log(5N)) primes. For every real x in the first H of J, the entire interval (x,x+x^θ] is in J: H≤x^θ≤5^θ H<3H. Prime powers of exponent at least two contribute O((log N)²) to its von Mangoldt sum. Indeed, for each exponent k≥2 successive kth powers in [N/2,6N] are separated by at least a constant times sqrt(N); an interval of length 3H contains O(1) such powers for each of O(log N) exponents. Thus that sum is less than x^θ/2 for large N. A sparse J therefore forces a subset of measure H of the exceptional set, using a bounded number of dyadic intervals to cover [N,5N].

Call a root bad if its open square shell contains even one such sparse J. Choose one sparse J per bad root. Their interiors are disjoint, even for consecutive integer roots, so their exceptional contributions are disjoint. The total number of bad m is at most N^(1−3θ/10+o(1))/H = M^(2−13θ/5+o(1)). There is no loss for counting possible window locations. Since θ>5/13 this is o(M/log M). A good shell supplies ≫L/log N primes in the first half of each interval I of length L≥128H: partition that half into full blocks of length 16H and use the defining lower bound on each. Boundary choices in open intervals can be handled by moving the blocks into their interiors, or deleting the two endpoints.

## From primes in the window to disjoint Sun representations

Fix a good root and its I. Work with primes in its first half. Let Y=M^κ for any fixed 0<κ<min(η,θ). Use a separated rectangle with F_s≤Y^(1/5) and Y^(1/2)≤F_t²≤Y^(3/4). For large M, all offsets F_s+F_t² are ≤Y and hence ≤M^η and o(L). Thus the resulting n belong to I. Choose a residue class s modulo 12 with F_s odd. Choose t modulo 12 so that F_t is odd or even as needed for the prescribed parity of n. Each index set has order log M. They are disjoint because the Fibonacci sizes in the second index range exceed those in the first. Different pairs have distinct offsets: successive admissible squared Fibonacci values in this range have gaps ≫Y^(1/2), while the possible ordinary shift varies by at most Y^(1/5).

For every integer n let its bipartite graph have an edge s,t when the residual n−F_s−F_t² belongs to the chosen primes. Write R_n for its number of edges, C_n for the number of unordered pairs of edges sharing a vertex and ν_n for its largest matching. The first-moment lower bound just proved gives Σ R_n ≫ L log M. The translated Selberg bound and Fibonacci singular-factor averages from SHORT-INTERVALS.md and index-disjoint-prime-representations.md give Σ C_n ≪ L log M. In detail, for a fixed nonzero difference D between two shifts sharing a vertex, the number of prime pairs in the window is ≪ L W(D)/(log L)² with W(D)=∏_(q|D,q>2)(1+O(1/q)); odd differences contribute zero. In the full O(log M)-long index intervals the factor W has bounded mean for D=F_i−F_j or F_i²−F_j², by the Fibonacci period collision and telescoping estimates in the latter paper. Summing over triples of indices costs O((log M)³), and log L is comparable to log M. The same one-prime sieve gives ΣR_n≪L log M.

The random ordering bound on the line graph gives ν_n ≥ R_n²/(R_n+2C_n) whenever R_n>0. Cauchy–Schwarz over n now gives Σν_n ≫ L log M. Each ν_n≤O(log M), so a positive proportion of the integers in I must attain ν_n≥c log M. Only the prescribed parity contributes, and we can repeat the argument for the other parity in the same good shell. Distinct offsets give distinct residual primes, and the matching enforces the two index restrictions. This completes the proof.

The analytic input is Gafni and Tao, arXiv:2505.24017, Theorem 1.2, equation (1.9), Table 1 and the discussion after Figure 3: https://arxiv.org/abs/2505.24017 . For the local combinatorial arguments see the two worker proofs above, including the independently developed incidence estimate at f56eb1ed898fdfaabf295633397b3235493ce639. This is a written theorem on true primes, with an independently reproducible rational bound. The unrestricted registered Lean problem remains open.
