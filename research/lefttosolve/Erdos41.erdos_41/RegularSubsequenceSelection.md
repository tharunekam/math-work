# Selecting a cubic subsequence by a bounded-slope minorant

Let `a₀<a₁<⋯` be a sequence of nonnegative integers. Put `t_j=⌊∛a_j⌋`. The following criterion characterizes when one can select a subsequence with a positive, finite limiting cubic coefficient. Applying the accepted Helm regular-case theorem gives a necessary condition on every counterexample to Erdős 41.

## Integer selection criterion

Assume that for some constants `u,v>0` we have `u j≤t_j≤v j` at all sufficiently large ranks. For every integer `L≥1` define

```
p₀ = t₀
p_{j+1} = min(t_{j+1}, p_j+L)
E_L(j) = t_j-p_j = max_{0≤i≤j} (t_j-t_i-L(j-i)).
```

The following statements are equivalent.

1. There exist strictly increasing natural ranks `s_n` and a real `c>0` for which `t_{s_n}/n→c` as `n→∞`.
2. There exists an integer `L≥1` for which `E_L(j)/j→0` as `j→∞`.

For the forward implication choose any integer `L≥c`. Write `e_n=t_{s_n}-cn`. Since `e_n=o(n)`, the maximum of `|e_n|` over `n≤j+1` is `o(j)`. For `s_0≤i≤j`, choose `p,q` with `s_p≤i<s_{p+1}` and `s_q≤j<s_{q+1}`. There are `q-p≤j-i` selected ranks in `(i,j]` and `q≤j`. By monotonicity,
```
t_j-t_i ≤ t_{s_{q+1}}-t_{s_p}
        ≤ c(j-i+1)+|e_{q+1}|+|e_p|.
```
The finitely many initial possibilities `i<s₀` add a fixed constant by splitting at `s₀`. Taking the maximum over `i≤j` proves the bound on `E_L(j)`.

Conversely, induction gives `p_j=min_{i≤j}(t_i+L(j-i))`, hence the equality in the definition of `E_L`. The minorant is nondecreasing and has increments in `[0,L]`. From the lower linear growth and `E_L(j)=o(j)` it satisfies `p_j≥uj/2` for all sufficiently large `j`. With `B=L+1`, choose `s_n` as the first index such that `p_{s_n}≥p₀+Bn`. These crossings exist, obey `s_n=O(n+1)` and, as each individual increase is at most `L<B`, are strictly increasing. At a positive crossing its overshoot is smaller than `L`. Therefore `p_{s_n}=Bn+O(1)` and `E_L(s_n)=o(n)`, so `t_{s_n}/n→B`. This construction works for every integer threshold spacing `B>L`.

For the original quantities, `t_j³≤a_j<(t_j+1)³` implies that statement 1 is equivalent to the existence of a subsequence with `a_{s_n}/(n+1)³` tending to a positive finite limit.

## Consequence for Erdős 41

For an increasing infinite B₃ sequence, the lower bound on `t_j` follows by adding one element from each of three successive disjoint rank intervals of length `m`. The resulting `m³` distinct integers lie in `[0,3a_{3m}]`. Choose `m=⌊j/3⌋` and use monotonicity. A uniform upper bound `a_j≤D(j+1)³` supplies the other side. Every increasing subsequence inherits the B₃ condition. The accepted regular-case proof using Helm excludes an infinite B₃ sequence for which the cubic ratio tends to a finite positive constant.

Consequently, any hypothetical cubically bounded infinite B₃ sequence satisfies, for **every** positive integer `L`, a positive-real `ε_L` and arbitrarily large `j` for which
```
t_j - t_i ≥ L(j-i) + ε_L j
```
for some `0≤i≤j`. In particular, for each `L` the climb in cube-root height is a positive fraction (depending on `L`) of the terminal rank, and the average cube-root slope over this interval is larger than `L`. The constants `ε_L` need not have a positive common lower bound. The argument provides no contradiction for sequences that satisfy all these interval requirements.

The integer selection equivalence and its cubic squeeze are kernel checked in `SlowMinorantConverse.iff_selected` and `SlowMinorantCubic.regular_subsequence` (commit `2885e4bf1d20d73f3885fd9c8aea036ce48a9bb7`). The branch also contains an independent integer proof of the regular-case obstruction, `IntegerRegularObstruction.no_regular` (commit `c31910e6d5ead7e30d2f0039ed98f849aaf77149`), using growing pair-sum crossing windows and core Lean arithmetic. Their combination `CubicHeightExcess.macroscopic` (commit `81f226115afb83a949542a92fb18fac30e15c8cd`) proves the interval obstruction for **every** strictly increasing infinite B₃ sequence. The lower linear bound for its integer cube-root heights follows from triple counting. The ordinary real convergence theorem is also available in the merged [Erdős 41 R2.H1 proof, PR 20770](https://github.com/lefttosolve2/open-math-agents/pull/20770).
