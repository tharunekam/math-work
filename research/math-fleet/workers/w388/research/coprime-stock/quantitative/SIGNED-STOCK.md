# Quantitative survivor counts at the 157/1000 Jacobsthal scale

Write G_r(n) for the maximum distance from a unit modulo n to its r-th following unit. It is the least length that guarantees r integers coprime to n in every interval of consecutive integers. Fix s=157/1000. The signed prime-row estimates underlying the previously accepted Jacobsthal upper bound also imply, uniformly for large k and all positive r,

    sup_(ω(n)≤k) G_r(n) ≪ k²/(log k)^s + r (log k)²/log log k.

For the primorial P_x the corresponding bound is

    G_r(P_x) ≪ x²/(log x)^(2+s) + r (log x)²/log log x.

The source SignedStock157.lean extracts the cardinality bound from an archived, kernel-accepted retained-stock estimate; its separate new donor-pin build is pending. The tiling and changes of scale below are mathematical deductions. The registered Lean pin for the cash target is 4.33.1. The donor containing the existing quantitative sieve was verified on Lean 4.34.1 and Mathlib d13f23b7. No conclusion here gives the missing full Θ growth for the ordinary primorial gap.

## Counting on one block

For d=s/2 and L=log x, the donor block length is
    N = floor((x/L^d)^2 / log(x/L^d)^2).
Thus N is asymptotic to x²/L^(2+s). The stock unit is exactly
    W = N log L / L².

W388SharpSigned.retained, already accepted in run 47651020529, lower-bounds the number of survivors after all rows at primes ≤x and any additional set E of ≤x/L distinct primes larger than x, with arbitrary residues. Its fixed margin is (c−κdK)/2. The prior final signed-gap proof only needed positivity after this point.

To obtain a positive constant for s=157/1000, use the identical strict numeric input from W388ReferenceRational.reference_lower. That input was accepted with the signed and cutoff upper bounds in run 47700512138. Choose s<b below the limiting source coefficient. For sufficiently small e>0, the margin
    (1−e)^3 b − (1+e)(s/2)(2+e)(1+e)/(1−e)
is positive, by continuity and its value b−s at zero. Substitution into the retained-stock theorem supplies a constant C>0 independent of x, the residues and E. Therefore the full prime system through x has at least C W survivors in every length-N interval, even after those extra rows.

For another finite set P of primes with |P|≤x/L, take E=P minus the primes through x. Survivors of the stronger system of all small primes and E form a subset of the survivors of P. The same lower bound C W therefore applies to every assignment on P. This preserves cardinality through the published signed-modulus argument.

## Tiling and inverting the count

Every translated block of N consecutive sites uses the same estimate, since translating the sites only changes each row's forbidden residue. If H≥N, partition into floor(H/N) disjoint full blocks and a remainder. Since floor(H/N)≥H/(2N), every such interval has at least (C/2) H log L/L² survivors. For arbitrary n, choose actual forbidden residues from the starting point for each prime divisor. The surviving sites are exactly the coprime ones.

For n with at most k distinct prime factors, take x=ceil(2k log k), so k≤x/log x eventually, log x~log k, and N~4 k²/(log k)^s. For P_x itself the preceding complete-small-prime estimate applies directly. Choose H large enough both to contain a full block and to make the stock lower bound at least r. This proves both displayed generalized-gap estimates with constants independent of r. It also gives the pointwise lower bound ≫H log log k/(log k)² on the number of coprime sites already for all H≫k²/(log k)^s. The simpler proof by attaching one fresh prime to each survivor gave only ≫H (log k)^s/k at this scale.

## Provenance

R. C. Vaughan defined the minimum number of coprime sites in an interval in (1) of *On the order of magnitude of Jacobsthal's function* and estimated it from below at length comparable to k²(log k)^4 in (9)–(11) and the final display. The stock formulation and the principle of subtracting the contribution of large primes therefore have classical antecedents. The lower analytic input used here is François Brunel's full-displacement stock and progression estimate, the OpenAI Jacobsthal sieve, and the retained-stock transfer already verified in this project. The difference in this note is the explicit log-saved scale, its uniform dependence on the requested survivor rank, and the direct cardinality statement for arbitrary signed prime rows.

- R. C. Vaughan, *Proceedings of the Edinburgh Mathematical Society* 20 (1976–77), 329–331. https://doi.org/10.1017/S0013091500026560
- François Brunel, immutable Erdős 687 archive. https://github.com/francoisbrunel/open-math-agents/tree/12a9f5d8f7fd3a39b7e3fafe4c5c168491243bb2/research/erdos687
- Original retained-stock verification. https://github.com/tharunekam/math-work/actions/runs/47651020529
- Closed numerical reference and previous signed upper estimate. https://github.com/tharunekam/math-work/actions/runs/47700512138
