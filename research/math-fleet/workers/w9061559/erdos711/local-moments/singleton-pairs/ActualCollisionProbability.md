# The probability of an actual two-row Hall obstruction

Let `X` be uniform modulo `lcm(1,…,n)`, let `H=2n−s`, and count hits in the integer slots `(X,X+H]`. Write `C(X)` for the number of pairs of distinct periods at most `n` whose rows each have one hit and share it. Let `P_n(s)=Pr(C(X)>0)` and `μ=E C(X)`. Throughout, `s` is a positive integer, `s→∞`, and `s=o(n)`. All logarithms are natural.

* For any fixed `ε>0`, if `s≤n^(1/2−ε)`, then `P_n(s)∼μ∼s³ log(s)/(4π²n²)`. In this range the first-moment constant is also the constant for the probability of an actual obstruction.
* For every fixed `θ>0.525` and `n^θ≤s=o(n)`, the probability is bounded above and below by positive constants depending only on θ times `min(1,s³ log(n)/n²)`.
* Put `S_n=(n²/log n)^(1/3)`. Then `P_n(s)→0` if `s/S_n→0`, and `P_n(s)→1` if `s/S_n→∞`. For fixed `t>0` and `s∼t S_n`, the estimates below give a positive lower bound depending on `t`. The law of the full count at this critical scale remains undetermined by these estimates.

The shifted-interval first moment and its error term are supplied by [IntegerSingletonPairs.md](IntegerSingletonPairs.md). The occupancy argument below establishes the actual-probability equivalent. The prime-factor argument uses only a uniform lower bound for prime counts in short intervals and a conditional second moment.

## Count occupied sites before estimating overlaps

Write `I={d≤n:2d>H}`. The only possible singleton offsets lie in the same block `H−n<y≤n`, of length `s`. Let `D_y` be the number of period rows whose unique hit is at `X+y`, and let `B` be the number of sites with `D_y≥2`. Then

```text
C = Σ_y binom(D_y,2),       P_n(s) = Pr(B≥1).
```

For each integer `D≥0`, the difference between `binom(D,2)` and the indicator of `D≥2` is at most `2 binom(D,3)`. Inclusion–exclusion for the occupied sites therefore gives

```text
0 ≤ μ−P_n(s) ≤ 2 Σ_y E binom(D_y,3) + E binom(B,2).
```

Set `U=Σ_{a<b in I} 1/lcm(a,b)`. For an integer interval of length `T` the gcd-weighted pair sum is `T² log(T)/(2ζ(2))+O(T²)`, uniformly in the location. This is the one-level coprime-count estimate in the companion proof, summed over the exact gcd. Here `T=s/2+O(1)` and both row periods are `n(1+O(s/n))`. Thus `U∼s² log(s)/(8ζ(2)n²)` and `sU∼3μ`.

For two distinct occupied sites choose a row pair at each site. Their moduli are `L_1,L_2`, the respective least common multiples of the two row periods. Writing `h=gcd(L_1,L_2)`, the simultaneous congruences require `h | (y−z)`. Hence `h≤s`. There are at most `s(s/h+1)≤2s²/h` choices for these two offsets. Each compatible choice costs exactly `h/(L_1 L_2)` in periodic density. Summing even over ordered pairs bounds `E binom(B,2)≤2s²U²=O(μ²)`. This bound holds throughout the stated regime.

For three distinct rows `a,b,c∈I`, the probability of all meeting at the same singleton is at most `s/lcm(a,b,c)`. Put `L=lcm(a,b)`. Since the difference between two periods in `I` is at most `s`,

```text
gcd(c,L) ≤ gcd(c,a) gcd(c,b) ≤ s².
```

Expanding a gcd as a sum of Euler totients bounds the total over possible third rows by

```text
Σ_{c∈I, c≠a,b} gcd(c,L)
  ≤ Σ_{k|L, k≤s²} φ(k)(s/k+1)
  ≤ (s+s²) τ(L).
```

Here `τ` counts positive divisors. Uniformly for `L≤n²` the divisor bound gives `τ(L)=n^o(1)`. For completeness, for each fixed `δ>0`, all sufficiently large primes satisfy `j+1≤2^j≤p^(δj)` for every integer `j≥1`. Each of the finitely many remaining primes contributes a finite constant to the same inequality. Multiplying over prime powers gives `τ(m)≪_δ m^δ`.

As `c≥n/2` eventually, the summed three-row contribution is `O(sU·s²n^(−1+o(1)))`. Combining both bounds gives

```text
0 ≤ μ−P_n(s) ≪ μ² + μ s² n^(−1+o(1)).
```

If `s≤n^(1/2−ε)`, then both `μ` and the relative error tend to zero. This proves the first claim for the complete family of periods.

## Independent prime residues once the small residues are fixed

Choose a fixed exponent `0.525<θ<2/3`. First suppose `n^θ≤s≤T S_n` with `T>0` fixed. Choose a constant `η>0` so that

```text
η < min((θ−0.525)/(1−0.525), θ/2, 1/3),       G = floor(n^η).
```

Use row periods `d=gp` in `n−s/4<d≤n`, with `g≤G` and `p` prime. All these primes exceed both `G` and `s` for large `n`. Such a prime occurs in only one selected row because the interval of possible periods is shorter than the prime. A selected period has exactly one representation of this form. Write `N_g` for the number of rows with cofactor `g`.

Baker, Harman and Pintz give the lower bound `π(x+x^0.525)−π(x)≥0.09 x^0.525/log x` for large `x`. Apply this to disjoint consecutive pieces of the prime interval `((n−s/4)/g,n/g]`, leaving at most one piece unfinished at its right endpoint. Its length `s/(4g)` exceeds `(n/g)^0.525` by a power of `n`, uniformly for `g≤G`, by the choice of η. Every piece has length comparable to `(n/g)^0.525`. Summing gives `N_g≫s/(g log n)`. The upper bound `N_g≪s/g` follows by counting integers. [Baker, Harman and Pintz, final estimate on p. 562](https://www.cs.umd.edu/~gasarch/BLOGPAPERS/BakerHarmanPintz.pdf#page=31)

Condition on `X` modulo `lcm(1,…,G)`. Denote this residue by `x`. The remaining residues of `X` at the selected primes are mutually independent and uniform by the Chinese remainder theorem. Put `d_0=floor(n−s/4)+1`. Use only the common central offset interval `J=(H−d_0,d_0]`, whose integer cardinality is at least `s/2`. For every selected row a hit in `J` is its unique hit.

Let `Y` count colliding pairs of selected rows with a hit in `J`. For rows `gp,hq` with `p≠q`, the permitted offsets satisfy `y≡−x mod lcm(g,h)`. Different permitted offsets yield disjoint events because `p>s`. Their conditional probability is their number divided by `pq`. Since `lcm(g,h)≤G²=o(s)`, that number is `≫s/lcm(g,h)` uniformly in `x`.

Writing `λ_x=E(Y|x)`, and using `1/(pq)≥gh/n²`, we obtain

```text
λ_x ≫ (s/n²) Σ_{distinct unordered rows i,j} gcd(g_i,g_j).
```

Expand the last sum by cofactors and discard its diagonal. The total diagonal is `Σ_g gN_g≪sG`. The sum before removing it is bounded below by a positive constant times

```text
(s/log n)² Σ_{g,h≤G} gcd(g,h)/(gh)
 = (s/log n)² Σ_{k≤G} φ(k)/k² · (Σ_{a≤G/k}1/a)²
 ≫ (s/log n)² (log G)³.
```

For the last bound restrict to `k≤√G`. The harmonic square is then `≫(log G)²`. Möbius inversion gives `Σ_{k≤R}φ(k)/k²=(log R)/ζ(2)+O(1)` from `φ(k)/k=Σ_{d|k} μ_M(d)/d`, where `μ_M` is the Möbius function. The diagonal is negligible. Thus for a constant `c_θ>0` and every small-modulus residue,

```text
λ_x ≥ c_θ s³ log(n)/n².
```

## The conditional second moment

Events for pairs of rows with disjoint private primes are conditionally independent. Two different pair events sharing a row must have exactly the same offset, because that row has only one possible hit in the window. For three selected rows `gp,hq,kr`, the conditional probability is at most

```text
(s/lcm(g,h,k)+1)/(pqr).
```

Use `N_g≪s/g` and `1/p≪g/n` to sum this over ordered triples, allowing all positive cofactors through `G`. Up to an absolute factor, the total joint contribution `R_x` from overlapping pair events is at most

```text
(s³/n³) [s Σ_{g,h,k≤G} 1/lcm(g,h,k) + G³]
 ≪ (s³/n³) [s (log(2G))⁷ + G³].
```

To see the exponent seven, the unrestricted number of ordered triples with specified lcm is multiplicative. Its value at `p^a` is `(a+1)³−a³`. For triples bounded by `G` their lcm is at most `G³`. The Euler product of the nonnegative weights is bounded by `∏_{p≤G³}(1+7/p+O(1/p²))≪(log(2G))⁷`, using the ordinary Mertens estimate for primes. The ratio `R_x/λ_x≪(s/n)(log n)⁶+G³/(n log n)` tends uniformly to zero.

The disjoint pairs of events contribute at most `λ_x²` to the second moment, so `E(Y²|x)≤λ_x²+λ_x+o(λ_x)`. Cauchy–Schwarz on the event `Y>0` gives

```text
Pr(C>0 | x) ≥ Pr(Y>0 | x) ≥ λ_x/(1+λ_x+o(1)).
```

This holds uniformly in `x`. The full-family upper bound is `P_n(s)≤min(1,μ)`. In the polynomial range under consideration, `log s` is comparable to `log n`, so these statements prove the claimed order. At `s∼tS_n` the same proof gives `liminf P_n(s)≥c_θ t³/(1+c_θ t³)` with `c_θ` independent of fixed `t`.

The obstruction event increases as the width `H` decreases through values at least `n`. An existing common singleton occurs at its first positive offset, which is at most either row period and hence still at most the new width. If `s/S_n→∞`, first compare with `s=floor(t S_n)` and then let `t→∞`. This gives the limit one and extends the order estimate to every larger `s=o(n)`. For `θ≥2/3` only this supercritical comparison is needed. The subcritical limit zero follows from the first moment for arbitrary growing `s=o(S_n)`.


A stronger numerical exponent follows if one uses Runbo Li's preprint as the analytic input. Its Theorem 2 reports a constant greater than 0.004 for intervals of length `x^(0.520+δ)` for any fixed `δ>0`. For fixed `θ>0.520`, choose `a` strictly between 0.520 and θ, use that density at exponent `a`, and require `η<(θ−a)/(1−a)`. The preceding proof then gives the same two-sided order for `n^θ≤s=o(n)`. This extension depends on the numerical sieve theorem in that preprint. The 0.525 result above uses the published Baker–Harman–Pintz estimate. [Li, version 8, Theorem 2](https://arxiv.org/html/2308.04458v8)

The arguments give an exact equivalent below each power strictly smaller than one half, and a two-sided order estimate above each power strictly greater than 0.525. They leave a gap between those uniform conclusions.

## Exact full-period test of the conditioning

For `n=180`, `s=18`, and the three periods `172=4·43`, `177=3·59`, `178=2·89`, the full period is 2,709,516. Enumerating every offset gives 2,707,956 offsets with zero colliding pairs, 1,558 with one, zero with two, and two with three. Thus 1,560 offsets have an obstruction. The 1,564 pair-occurrences include both triple collisions. The individual pairs occur 178, 354 and 1,032 times respectively.

The verifier checks the pair and shared-row three-way formulas separately in all twelve residue classes modulo `lcm(4,3,2)`. It finds one three-way collision in class 8 and one in class 9. All counts use integers smaller than 2⁵³. From this directory run

```sh
node check_actual_collision_probability.js
```

The exact source was replayed under ECMAScript V8. Its output is recorded in [actual-collision-receipt.json](actual-collision-receipt.json). The finite example checks the counting identities on these three rows. The estimates for growing `n` follow from the proofs above.
