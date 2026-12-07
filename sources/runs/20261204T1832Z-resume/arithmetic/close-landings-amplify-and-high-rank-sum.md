# Close prime landings at 3/4

Paper-level arithmetic results for the existing w28 Erdős 50 investigation. Throughout, n is squarefree and supported on primes 5 modulo 6. Write x=3/4, r(n)=φ(n)/n, k=4φ(n)−3n, A=4φ(n)/k, and W(n)=1/[k log²(2A)] when k>0. Positive nodes in this subtree have k≡1 (mod 6). For an immediate positive eligible-to-eligible extension n→nq let u=q−A>0; the new defect is k′=ku, the new scale is A′=A(q−1)/u, and eligibility means P⁺(n)<A and q<A′. A close edge here satisfies u<A^(1/10). All logarithms are natural.

**1. Unbounded amplification.** For every sufficiently large prime q≡5 (mod 6) there is such a close edge with all prime factors of n less than 2q/3 and

    u ≍ (log q)^11/q,       W(nq)/W(n) = (1+o(1))/(9u) → ∞.

In particular even a single close child admits no uniform upper bound by a constant times its parent weight. The examples have ω(n)≫q/log q.

**2. Finite aggregate at high rank away from extremely small offsets.** Fix B>0 and δ>0. The sum of W(nq) over all close edges satisfying both

    u ≥ q^(−B),       ω(n) ≥ (B+1+δ) log q / log log q

is finite. There is no condition on any ancestor, nor any bound on rank or on the total number of interruptions of eligibility. This includes all sufficiently large examples in part 1 with B=1.

### Construction for part 1

Put L=log q, a(t)=log(t/(t−1)), and E=L^11/q³. We construct a subset of primes p≡5 (mod 6), p<2q/3, whose sum of a(p) falls just below

    Y=log(4/3)−a(q)−E,

with shortfall O(E). The only prime-counting input is π(z;6,5)=Li(z)/2+O(z/log²z). See Bennett, Martin, O’Bryant and Rechnitzer, Illinois Journal of Mathematics 62 (2018), Theorem 1.3, formula (1.13), p. 431: https://personal.math.ubc.ca/~bennett/BeMaObRe-IJM-2018.pdf . In particular every fixed proportional subinterval of [q/8,q] contains ≍q/L such primes. Individual short intervals need no prime-counting lower bound.

On [q/3,2q/3], −a′(t)=1/[t(t−1)]≍q⁻², and a″(t)=(2t−1)/[t²(t−1)²]≍q⁻³. All the comparable bounds used below have absolute constants.

First partition [q/3,q/2) into consecutive cells of length H=L⁴, the final cell possibly shorter. In each cell with N primes, discard at most one so that 2m remain and pair the ith smallest with the (i+m)th smallest for i=1,...,m. For a pair p<p′ select p′ by default; changing to p adds a(p)−a(p′). This increment is at most CH/q² and at least cm/q², since p′−p≥m. There are O(q/H) cells and the sum of their m is ≫q/L, including after discarding. Cauchy–Schwarz gives Σm²≫qH/L². The total available increment is therefore ≫H/(qL²)=L²/q; the maximum individual increment is O(L⁴/q²). Each final selection includes exactly one prime from every retained pair, proving the rank claim.

Independently partition [q/2,2q/3) into cells of length T=L^10, again allowing a shorter final cell. Pair consecutive primes disjointly in each cell, ignoring at most one. The number of pairs is ≫q/L, and their gaps sum to at most q because their intervals have disjoint interiors. For a sufficiently large absolute C there remain ≫q/L pairs with gap at most CL. Some integer d≤CL is the gap of ≫q/L² pairs. Keep only these pairs, each written (p,p+d).

Within each cell order the retained pairs by their starts, discard at most one, and pair the bottom half with the top half matching by order. A resulting quadruple with p<p′ has a binary choice between {p+d,p′} by default and {p,p′+d} after the switch. Its positive increment is

    [a(p)−a(p+d)]−[a(p′)−a(p′+d)]
      = ∫₀ᵈ ∫ₚᵖ′ a″(s+t) ds dt ≍ d(p′−p)/q³.

The integration arguments stay in the fine band. Hence the increment is O(dT/q³)=O(E). In a cell containing 2m retained equal-gap pairs after discarding, every matched pair of starts has separation at least m. There are O(q/T) cells and Σm≫q/L² because q/T=o(q/L²). Thus Σm²≫qT/L⁴, and the total of the fine increments is ≫dT/(q²L⁴)≫L⁶/q². All options are disjoint between switches and between bands.

The sum S₀ of a(p) over all default choices is O(1/L) by the macroscopic prime bound. For large q, Y−S₀ is positive and tends to log(4/3). To achieve an initial shortfall ≤10/q, process in increasing order the primes 5 modulo 6 in [q^(1/4),q/4), adding a(p) whenever it fits the remaining target Y−S₀. Partial summation of the displayed prime estimate, and a(p)=1/p+O(p⁻²), give

    Σ_{q^(1/4)≤p<q/8, p≡5 (6)} a(p) = (1/2)log 4 + o(1) > log(4/3).

Thus an omission has already occurred by q/8, and the remaining target is O(q^(−1/4)). If its final value were ≥10/q, every prime of the progression in [q/8,q/4) would have been accepted, since each costs less than 10/q. Their total is ≫1/L, an impossibility. The primes used in this stage are disjoint from both switch bands.

Given nonnegative available increments of total at least a residual R≥0 and maximum M, a prefix of the increments in any order leaves a residual in [0,M] (use the last partial sum ≤R). Apply this first to the H-cell switches, whose total eventually exceeds 10/q, then to the T-cell switches, whose total exceeds the preceding O(L⁴/q²) shortfall. We obtain a squarefree product n with 0≤Y−Σ_{p|n} a(p)≤CE. Therefore

    E ≤ e=log(r(nq)/x) ≤ (C+1)E.

In particular r(n)>r(nq)>x. Substituting r(n)=x q exp(e)/(q−1) gives exactly

    u=q−A=q(q−1)(exp(e)−1)/[1+q(exp(e)−1)] ≍ L^11/q.

Hence A∼q>P⁺(n), and A′=A(q−1)/u≍q³/L^11>q. Both nodes are eligible in the stipulated subtree. All their ancestors have positive defect by monotonicity of r under adjoining primes. The exact weight quotient is u⁻¹[log(2A)/log(2A′)]², giving the factor 1/9 asymptotically.

### Proof of part 2

Work in a dyadic terminal-prime block Q≤q<2Q. Here k=(3n)/(A−1)≫n/Q, since 1<A<q. Therefore

    W(nq) ≤ C Q/(n u).

For each fixed parent there is at most one integer q with 0<q−A<1. If it satisfies u≥q^(−B), its reciprocal offset is O_B(Q^B). The sum of 1/(q−A) over any integers in the block with q−A≥1 is O(log(2Q)) by unit spacing (here A>1). Thus the whole eligible close contribution per qualifying parent is O_B(Q^(B+1)/n).

For Q sufficiently large put r=ceil((B+1+δ)log Q/log log Q). The rank condition implies ω(n)≥r by monotonicity, and P⁺(n)<2Q. Set S=Σ_{p<2Q, p≡5 (6)}1/p=O(log log Q) by partial summation. Dropping all other restrictions on n and expanding powers yields

    Σ_{P⁺(n)<2Q, ω(n)≥r} 1/n ≤ Σ_{j≥r} S^j/j! ≤ 2(eS/r)^r
                                 ≤ Q^(−B−1−δ/2)

for sufficiently large Q. In the first sum n remains squarefree and supported on the progression. The last step uses log(r/(eS)) ≥ log log Q−2 log log log Q−O_B,δ(1). This gives O(Q^(−δ/2)) for each dyadic block. The bounded Q blocks contain only finitely many parents. Summing proves the claim.

The construction rules out contraction bounds imposed separately at each eligible parent. The aggregate estimate still leaves smaller ranks and offsets below q^(−B) at larger ranks. It gives neither divergence nor convergence of the complete close-edge series. The derivative assertion in Erdős 50 remains open here. These arguments have not been formalized in Lean.
