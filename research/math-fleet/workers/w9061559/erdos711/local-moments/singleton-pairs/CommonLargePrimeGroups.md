# Probability of an actual two-period Hall obstruction at every scale

Let `X` be uniform modulo `lcm(1,…,n)`, and let `C(X)` count unordered pairs of distinct positive periods at most `n` whose unique hits in `(X,X+2n−s]` coincide. Write `P_n(s)=Pr(C>0)` and `μ=E C`. For all integer sequences with `s→∞` and `s=o(n)`,

```text
P_n(s) ≍ min(1, s³ log(s)/n²).
```

All comparison constants can be absolute. Below each fixed power `n^(1/2−ε)` the stronger equivalent `P_n(s)∼μ∼s³ log(s)/(4π²n²)` holds by the companion paper. The argument here provides the matching order in the intermediate square-root range and up to the critical scale. Its use of primes is confined to an ordinary fixed range of exponents. [First moment](IntegerSingletonPairs.md) · [Small-width equivalent and independent supercritical proof](ActualCollisionProbability.md)

## A family of common prime factors

Put `S=(n²/log n)^(1/3)`. It is enough initially to consider `n^(2/5)≤s≤S`. All estimates below also hold, for any fixed positive `T`, throughout `n^(2/5)≤s≤T S`. Fix `β₁=7/20` and `β₂=3/8`. Let `Q` be the primes in `(n^β₁,n^β₂]`. A group indexed by `p∈Q` consists of periods `pa` with `a∈I_p=((n−s/4)/p,n/p]∩ℤ`. A row may participate in more than one group.

The count of integer slots in the cofactor interval is `t_p=s/(4p)+O(1)`; it tends to infinity by a power of `n`, uniformly in `p`. We have `a∼n/p`. Let `d₀=floor(n−s/4)+1`, `H=2n−s`, and `J=(H−d₀,d₀]∩ℤ`. This central set has `s/2+O(1)` integer slots. Every hit of a selected row in `J` is its unique hit in the original window.

Let `ν₀` be the expected total number of labeled pair-occurrences over all groups and offsets in `J`. For a fixed `a<b` in `I_p` and offset `y`, the exact probability is `1/(p lcm(a,b))` because `lcm(pa,pb)=p lcm(a,b)`. The equality holds even if a cofactor itself contains a selected prime. The shifted-interval gcd sum from the first-moment paper gives uniformly

```text
Σ_{a<b in I_p} 1/lcm(a,b)
  ∼ (p/n)² t_p² log(t_p)/(2ζ(2))
  ∼ s² log(s/p)/(32ζ(2)n²).
```

The location-independent relative error in the gcd sum is `O(1/log t_p)`. The denominators introduce a uniform `O(s/n)` relative error. Also `log t_p≥(2/5−β₂+o(1))log n`. By partial summation of the ordinary prime number theorem, `Σ_{p∈Q}1/p→log(β₂/β₁)>0` and `Σ_{p∈Q}(log p)/p∼(β₂−β₁)log n`. It follows that `ν₀≍s³ log(n)/n²≍μ`. Along any subsequence with `log s/log n→α`, the ratio of the raw labeled mean to `s³ log(n)/n²` tends to

```text
[α log(β₂/β₁)−(β₂−β₁)]/(64ζ(2)).
```

This is positive because `α≥2/5>β₂`. It is the constant for the raw labeled pair count.

## Mark sites with boundedly many group labels

Mark a site `X+y` when no more than sixteen primes in `Q` divide it. Condition on any raw labeled pair at `y`. The lcm of its two row periods is at most `n²`; it contains at most five primes greater than `n^(7/20)`. For each other prime `q∈Q`, CRT gives conditional probability `1/q` that `q|X+y`. Therefore the expected number of group primes dividing this site is at most `5+Σ_{q∈Q}1/q≤6` for all large `n`. Markov's inequality preserves at least a fixed positive fraction of the raw expectation after marking, uniformly in the pair, the offset and the cutoff. Write `Z` for the marked labeled pair count, so `E Z≍ν₀`.

Let `D_{p,y}` count rows of the group with a singleton at `y`. If a marked site is occupied by a pair in group `p`, then `p|X+y`. Thus at most sixteen distinct group labels can occupy one marked site. Within a group the difference `binom(D_{p,y},2)−1_{D_{p,y}≥2}` is at most `2binom(D_{p,y},3)`. We next show that the expected total number of these triple occurrences is `o(ν₀)`.

## Same-site triples

For distinct `a,b,c∈I_p`, put `L=lcm(a,b)`. Since any difference of distinct cofactors in the interval has magnitude at most `t_p`,

```text
gcd(c,L) ≤ gcd(c,a) gcd(c,b) ≤ t_p².
```

Expanding the gcd by Euler totients and counting multiples gives

```text
Σ_{c∈I_p,c≠a,b} gcd(c,L)
  ≤ Σ_{k|L,k≤t_p²} φ(k) (t_p/k+1) ≤ (t_p+t_p²)τ(L).
```

Here `L≤n²` and `τ(L)=n^o(1)` uniformly by the elementary divisor bound. As `c∼n/p`, the sum of reciprocal triple lcms in this group divided by its reciprocal pair-lcm sum is `O(n^o(1) s²/(np))`. For the three actual periods the exact lcm is again `p` times the cofactor lcm. Summing over the same offsets `y∈J`, and dropping marks for the upper bound, the expected triple count is at most `n^(1/3−7/20+o(1))ν₀=o(ν₀)`, because `s≤TS`. All estimates here are uniform over the whole prime band and the specified cutoff range.

Let `B` count distinct marked sites supporting at least one selected pair. The preceding inequalities give `E Z−o(ν₀)≤16 E B`; also `B≤Z`. Therefore `E B≍ν₀≍μ`. This argument accounts both for several pairs within one group and for possible repeated representations across different groups.

## Distinct-site overlaps

Every singleton offset lies in a fixed integer block of length `s`. Let `U=Σ_{d<e,2d>H}1/lcm(d,e)` over the entire period family. The full-family gcd calculation gives `sU∼3μ`. To bound `E binom(B,2)`, choose one actual row pair at each distinct site, dropping marks and group restrictions. The pair lcms are `L₁,L₂`. Their two offsets must agree modulo `h=gcd(L₁,L₂)`; hence `h≤s`. At most `s(s/h+1)≤2s²/h` offset pairs can contribute, each with density `h/(L₁L₂)`. Summation over all ordered row pairs bounds `E binom(B,2)≤2s²U²=O(μ²)`.

Cauchy–Schwarz on the event `B>0` now gives

```text
P_n(s) ≥ Pr(B>0) ≥ (E B)²/[E B+2 E binom(B,2)] ≫ μ/(1+μ).
```

The full-family upper bound is `P_n(s)≤min(1,μ)`. If `s≤n^(2/5)`, use the complete first-moment equivalent from the companion proof with `ε=1/10`. For `s≥S`, use the bound at `floor(S)` and monotonicity: shortening the window through widths at least `n` preserves an existing common singleton. This proves the claimed order for every `s→∞` with `s=o(n)`.

The order estimate alone gives a strictly positive lower bound above criticality. The separate conditional second-moment proof in the companion note establishes convergence to one when `s/S→∞`. The limiting distribution of the full count at fixed critical width remains undetermined here.
