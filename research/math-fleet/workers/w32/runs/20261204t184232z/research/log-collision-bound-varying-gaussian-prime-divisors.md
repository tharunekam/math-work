# A logarithmic collision bound for arbitrary pair-dependent Gaussian divisors

Let A,B⊂Z[i] be disjoint sets of n≥2 points with N(a−b)≤X for all cross pairs. Let ℘ be any finite set of split rational primes, and d≥1 a real number. Suppose that, for every cross pair,

    ∑_{p∈℘: p|N(a−b)} log p ≥ log d.

Thus the witness may use different primes and conjugate orientations for every pair. We prove

    n ≤ C (X/d) · exp(2 Σ_{p∈℘} (log p)/p + (2/n) Σ_{p∈℘} log p)

with an absolute constant C. There is no condition on any individual divisor relative to the box side. The proof compares all n² cross pairs to the internal differences of both colors.

## Tagged primes consume the internal norm budget

For a Gaussian prime ideal λ, let T_UV(λ) count ordered pairs (u,v)∈U×V with u−v∈λ, including diagonal pairs when U=V. If a_t,b_t are the occupancy counts of A,B in residue t modulo λ, then

    T_AA(λ)+T_BB(λ)−2T_AB(λ)=Σ_t (a_t−b_t)² ≥0.

Tag both Gaussian primes above every p∈℘. Each tagged rational p dividing a positive cross norm has at least one orientation dividing the difference. Sum the last inequality against log Nλ over the tagged primes and remove the n diagonal pairs of each color at each λ. The tagged contribution to the internal off-diagonal sum, divided by 2n², is at least

    log d − (2/n) Σ_{p∈℘}log p.

For every other Gaussian prime λ with Nλ≤n, Cauchy–Schwarz on its Nλ residue classes gives T_UU(λ)≥n²/Nλ for each color. Removing the diagonals and summing their normalized weighted contributions yields at least

    Σ_{Nλ≤n} (log Nλ)/Nλ − (1/n)Σ_{Nλ≤n}log Nλ
       − 2 Σ_{p∈℘} (log p)/p
    ≥ log n − O(1) − 2 Σ_{p∈℘}(log p)/p.

Only positive reciprocal terms were charged when omitting the tagged ideals, so the inequality is valid also for tagged p>n. The two collections of prime ideals are disjoint. For any nonzero same-color difference z, the sum of log Nλ over its distinct prime ideal factors is at most log N(z). A pin of the opposite color places the entire same-color set in a disk of radius √X, so N(z)≤4X. Thus the entire normalized internal sum is at most log(4X). Combining the upper and lower estimates proves the assertion.

## Gaussian Mertens estimate with a bounded additive error

Here are details of the elementary analytic input. Write C(t) for the number of nonzero Gaussian integral ideals of norm ≤t. There are four generators for each such ideal and the number of lattice points in the radius √t disk is πt+O(√t) for t≥1, by unit-square packing around the boundary. Therefore C(t)=πt/4+O(√t). Let ψ_G(t)=Σ_{Nλ^j≤t}log Nλ. Each rational prime supplies at most two split-ideal terms for each rational prime-power level; at an inert prime the norms are p² with log norm 2log p, and the ramified prime has norm 2. Consequently ψ_G(t)≤2ψ_Q(t)≪t by the ordinary elementary Chebyshev estimate. Partial summation gives Σ_{Nλ^j≤t}(log Nλ)/√(Nλ^j)≪√t.

Unique prime-ideal factorization gives

    Σ_{NI≤t}log NI = Σ_{Nλ^j≤t} (log Nλ) C(t/Nλ^j).

The left side is (π/4)t log t+O(t) by partial summation of C. Inserting its disk estimate on the right gives (π/4)t Σ(log Nλ)/(Nλ^j)+O(t) by the preceding bound. Division yields log t+O(1) for the prime-power sum of reciprocally weighted logarithms. Terms j≥2 contribute O(1) in total, by comparison with Σ_{m≥2}(log m)/m² or by the same Chebyshev bound. This proves the required Σ_{Nλ≤t}(log Nλ)/Nλ=log t+O(1), and Σ_{Nλ≤t}log Nλ≪t follows directly from ψ_G.

## Consequence for the complete scalar cover

For ℘⊂[P,cP], fixed c>1, elementary Chebyshev gives Σ_{p∈℘}(log p)/p=O_c(1). If n≥|℘|log(2cP), the theorem gives n≪_c X/d. In particular, suppose every cross norm is a multiple of some member of an arbitrary family 𝒟 of squarefree split products on ℘. Take d=min 𝒟 and discard unused members above X if necessary. The actual scalar union of represented positive multiples up to X contains the full single leaf d·{s≤X/d: s is a sum of two squares}. Its size is ≥c (X/d)/√log(2X) by the lower Landau–Ramanujan estimate, since split products preserve representability. Hence the scalar union cannot certify an o(n/√log n) palette whenever X≤n^C₀ and the displayed cardinality condition holds.

For a growing k-of-r problem on one dyadic alphabet, X≥P^k because at least one nonzero witness occurs. Thus for k→∞ and polynomial height one automatically has n≥P^(k/C₀)≫r log(2cP), since r≤cP. This proves the obstruction for all the large-individual-divisor and high-agreement regimes, including r≈k² and P≈k⁴ when the generators have size comparable to X. No finite period, equal distribution of residue classes, choice of fixed orientation, or lower bound on the number of generators is needed. The argument does not assert that every scalar multiple in this envelope occurs as an actual cross norm. A construction that omits further scalar values by another mechanism requires separate analysis.

The logarithmic collision argument is ordinary mathematics, not a proof of the balanced Erdős 661 statement.
