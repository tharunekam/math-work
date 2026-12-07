# Removing bounded-offset chains at every real centre

Fix 0<x<1. For a squarefree positive integer n write d=φ(n)−xn. Retain the eligible vertices d>0 and A=φ(n)/d>P⁺(n), with P⁺(1)=1. Give them weight W=1/[d log²(2A)]. In the increasing-prime tree extend n to nq by an odd prime q>P⁺(n) and retain an edge only when its child is also eligible. Then with u=q−A>0 the exact identities are

    d'=u d,       A'=A(A+u−1)/u,
    W'/W=(1/u)[log(2A)/log(2A')]².

These are algebraic identities, not prime-distribution estimates. We consider positive edges only.

**Uniform reduction for all positive defects.** Retain only edges with 1/2≤u≤64 and A≥A₀ for a sufficiently large absolute A₀. Let R_x be all eligible vertices with no incoming *retained* edge. Then for any x the entire eligible series is finite if and only if the R_x series is finite. Indeed

    Σ_{R_x} W ≤ Σ_eligible W ≤ 50 Σ_{R_x} W

where infinite sums are permitted. Both constants A₀ and 50 can be chosen independently of x.

To prove this, the increasing list of eligible prime offsets in the interval has successive spacings at least 2, since q is odd. Its j-th entry, numbered from zero, is at least 1/2+2j and j≤31. Thus

    Σ 1/u ≤ Σ_{j=0}^{31} 2/(4j+1) < 3.85.

The last exact rational inequality can be checked by adding 32 fractions. Uniformly on the compact interval in u, log(2A')=2 log A + O(1) as A→∞. Consequently the squared logarithm ratio is ≤0.98/3.85 for all sufficiently large A, since its limit 1/4 is strictly smaller. The sum of the retained child weights at each vertex is therefore ≤0.98 W; vertices below A₀ have no retained children. Upward ancestry is unique (remove the largest prime), and each parent is strictly smaller than its child. Every vertex thus reaches a unique element of R_x. Summing each generation of this forest costs at most 0.98 times the preceding one, which gives the bound 50 by summing a geometric series of nonnegative weights. When the graph discards some intermediate edges, their children simply become roots of the retained forest. No claim of growth, distribution, or convergence of R_x is used.

**Exact unit edges.** For u=1, A'=A² and d'=d. The prime is q=A+1. In particular A is an integer ≥2 on a retained parent (A>1 and q is prime; q=2 is impossible). There is at most one such child at a vertex. As A≥2,

    [log(2A)/log(2A²)]² ≤4/9.

The same forest proof gives a support-free, defect-uniform upper factor 9/5 for the eligible series relative to the vertices with no immediate eligible unit-edge parent, with *no* large-A cutoff. Irrational x permits no exact unit edges because A=q−1 would give x=φ(n)(1−1/(q−1))/n. For a rational x=a/b this removes all defect-preserving eligible edges simultaneously, with no growth loss when summing over the integer defects bφ(n)−an. The specialist defect-one weight at x=3/4 admits the stronger 25/16 coefficient; the argument here is complementary since the defects may vary and the first assertion also covers irrational x.

This is an unconditional pruning equivalence, not convergence of the remaining forest roots. It gives no bound for positive offsets u<1/2 or u>64, negative crossings, or excursions. It does not contradict any positive-derivative model or finish Erdős 50. For the exact row identity and prior first-return analysis see the branch note at Git blob 801079ec0ead7050bcc019bab60976647564732b.
