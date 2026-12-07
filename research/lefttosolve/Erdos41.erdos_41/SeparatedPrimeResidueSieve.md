# A cubic-price sieve for affine intervals at many primes

Let A be an ordinary B₃ row of n distinct sites in an integer interval of diameter R, and Q≥2. For each prime p≤Q, let Δₚ be the largest discrepancy

    | #{a∈A: u a mod p ∈ I}/n − |I|/p |

across all u≠0 mod p and all cyclic intervals I of residue classes. Put sₚ=|A mod p|. Then the following two different losses can be charged to the same finite budget:

    Σ_{p≤Q} max{Δₚ⁶/3888, (p/sₚ−1)³/(p−1)²} ≤ 6(Q²+6πR)/n³.                 (1)

Every collection of pairwise coprime integer moduli ≥2 obeys the same inequality, taking the maximum over unit multipliers at each modulus. The moduli and intervals may be chosen after examining the row. Only the largest modulus enters the right side. In particular, for a cubic-span row R≤Dn³, at most 23328(1+6πD)ε⁻⁶ primes through n^(3/2) admit an affine interval of discrepancy ≥ε.

Here is a short direct proof of the physical Fourier budget. Normalize F(t)=n⁻¹ Σ_a e(at), where e(t)=exp(2πit). The integral of |nF|⁶ over the circle counts ordered triple collisions. By B₃ it is precisely 36 binom(n,3)+9n(n−1)+n=6n³−9n²+4n. For a collection of δ-separated points θ and a trigonometric polynomial T of frequency diameter L, integration of the variation of |T|² on the pairwise disjoint length-δ intervals centered at θ gives

    Σ_θ |T(θ)|² ≤ δ⁻¹ ∫|T|² + ∫|(|T|²)'| ≤ (δ⁻¹+2πL)∫|T|².

Indeed one value on each interval is at most its mean. For the second inequality center the frequencies by multiplication by e(−ct), where c is the midpoint of the frequencies. Parseval bounds the derivative of this centered expression in L² by πL‖T‖₂. Its modulus squared is unchanged, and Cauchy–Schwarz gives the factor 2. A half-integral center causes no problem since frequency differences remain integers. Apply this to T=F³, L≤3R. The nonzero fractions k/q mod 1 for the selected pairwise coprime q≤Q are distinct even if k and q have a common factor, and any two are separated by at least Q⁻². Their total sixth power is bounded by the right side of (1). The classical additive large sieve can sharpen the constant on R; the displayed bound uses only Parseval and calculus.

For an interval I in Z/qZ use Haar-normalized finite Fourier coefficients. At frequency k≠0 its coefficient has modulus ≤1/(2 min(k,q−k)), by the geometric-series identity and sin(πx)≥2x for 0≤x≤1/2. Thus its nonzero coefficients have 6/5 norm to the sixth power ≤[2·2^(−6/5)·(1+∫₁^∞ x^(−6/5)dx)]⁵=3888. Finite Hölder bounds Δ_q⁶/3888 by Σ_{k=1}^{q−1}|F(k/q)|⁶; multiplying the residues by any unit permutes these frequencies. For μ the empirical distribution mod q, Parseval and support Cauchy–Schwarz give Σ_{k≠0}|F(k/q)|²=qΣ_r μ(r)²−1≥q/s_q−1. Finite Hölder again yields the second loss in (1). Each modulus thus pays the larger cost. Summing proves (1).

## Conditional zero with drifting primes

Let H⊂ℕ be any host. For each N and any pairwise coprime collection of moduli q≤√N, suppose H∩[1,N] misses a nonempty affine interval of at least δ_q q residue classes modulo q. Every B₃ subset A⊂H then satisfies

    |A∩[1,N]|³ · Σ_q δ_q⁶ ≤ 23328(1+6π)N.

The same bound holds with δ_q⁶ replaced by 3888(q/s_q−1)³/(q−1)² when the host occupies at most s_q classes. For mixed certificates use the maximum as in (1). Divergence of the cost along any cofinal sequence forces the original liminf to be zero. If the cost tends to infinity for all late N, the normalized counts tend to zero. No single prime, residue interval, or choice of multiplier needs to persist between cutoffs. In particular infinitely many distinct primes with fixed proportional affine holes on an entire host suffice even when their reciprocal sum converges. Sparse lacunary prime families of this type can have bounded support-size product in `HereditaryResidueSieve.md` while their geometric holes have diverging total cost here.

The separated sixth-moment argument builds on the branch's persistent Bohr spectrum in `MaximalFourierPhaseDimension.md`. The finite prime-by-prime affine-interval and occupied-palette losses above include moduli varying with the physical sample. Classical large-sieve reference: H. L. Montgomery and R. C. Vaughan, *The large sieve*, Mathematika 20 (1973), 119–134, <https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf>.
