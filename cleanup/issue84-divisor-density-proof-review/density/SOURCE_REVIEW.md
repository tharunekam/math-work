# Source review of the positive natural density question for A382837

Shreyansh Jaiswal’s OEIS entry defines A382837 as the positive integers $n$ with $n-\chi(n)>\varphi(n)$. The entry says, “It appears that this sequence probably has a nonzero natural density.” Its separate numerical observation gives an estimate near $0.08$ from counts through $10^6$. The qualitative claim asks for a strictly positive ordinary natural density. [OEIS A382837](https://oeis.org/A382837) · [OEIS source record](https://oeis.org/A382837/internal)

The Lean target uses all positive divisors. For $d_1=n>d_2>\cdots>d_k=1$, it takes $\chi(n)=\sum_{j=1}^k(-1)^{j-1}d_j$, including $\chi(1)=1$. This is the divisor convention used by A071324. [OEIS A071324](https://oeis.org/A071324)

| Source quantity | Lean definition |
|---|---|
| Alternating divisor sum | `A071324.chi n` sorts `n.divisors` by decreasing order, then evaluates `alternatingDivisors` in ℤ. |
| Strict membership inequality | `A382837Density.member n` is `(n.totient : ℤ) < (n : ℤ) - A071324.chi n`. Integer subtraction preserves the sign of the difference. |
| Finite frequency | `A382837Density.frequency N` filters `Finset.Icc 1 N` by that membership, casts its cardinality to ℝ and divides by $N$. The limit as $N$ tends to infinity depends only on positive sample sizes. |
| Existence and positivity | `A382837Density.density_exists : A382837Density.DensityExists` asserts existence. `A382837Density.positive_density_exists` asserts the existence of a strictly positive real $d$ with those frequencies tending to $d$. Both declarations have zero hypotheses. |

The exact type of the final result is

```lean
A382837Density.positive_density_exists :
  ∃ d : ℝ, 0 < d ∧ Filter.Tendsto A382837Density.frequency Filter.atTop (nhds d)
```

The sample frequency includes the factor $1/N$, so the type expresses ordinary natural density. The proof uses the equivalence `member_iff_deficit_pos` only for $n>0$, exactly the integers counted in the definition. [Target source at the successful run](https://github.com/tharunekam/math-work/blob/4b90452ca3da6f12dc4b660da07393cc4907947c/cleanup/issue84-divisor-density-proof-review/density/lean/TotientDensityTarget.lean)

## Frozen source checked in run 6

| File | Bytes | SHA-256 |
|---|---:|---|
| `A071324Statement.lean`, shared divisor definitions | 1,048 | `ff3bd03c574cdebd29d672194cf938ddbfe02a645af61c44eb1f7aa4eb69b0ff` |
| `TotientDensityTarget.lean`, integer inequality and frequency | 470 | `a8739abe3cd3dcec94717733a9cbbf1b16dd4275e01fc3ec4b62b6aeb51d2adf` |
| `PositiveProgression.lean`, the positive lower bound | 2,910 | `d6c3d6f1994a6e2e9bf04f9121fd12d09e3cfcaadf6b8f88ea2d8a2e81252ebf` |
| `DeficitAssembly.lean`, both unconditional declarations | 6,440 | `96e1dd62fa7df9ac45a0b64a20be03495b9c1886c901be0e84d90ad08bce8c5c` |

I compared all four files byte for byte with the downloaded compiler artifact. In the final version of `PositiveProgression.lean`, the proof identifies the divisors through 8 by sortedness and membership and computes the alternating reciprocal cutoff as 533/840. The totient cutoff is 8/35. The error bound 1/8 gives a deficit of at least 1/84 on every positive multiple of 8!, which is sufficient for strict membership.

The positive declaration composes `positive_density_of_exists` with the original unconditional `density_exists`. Adding this declaration preserved both the exact existence proposition and its proof expression. [Assembly at the successful run](https://github.com/tharunekam/math-work/blob/4b90452ca3da6f12dc4b660da07393cc4907947c/cleanup/issue84-divisor-density-proof-review/density/lean/DeficitAssembly.lean)

## Attribution and catalogue scope

On April 13, 2025, Ivan N. Ianakiev recorded that every positive multiple of $210$ belongs to A382837. This implies a lower natural density of at least $1/210$ and gives the same bound for the natural density once its existence is established. The Lean derivation of strict positivity uses the simpler progression $8!\mid n$, giving $d\ge 1/40320$. The analytic argument addresses convergence of the entire sequence of counting frequencies. [OEIS comment and attribution](https://oeis.org/A382837/internal) · [Jaiswal’s paper](https://oeis.org/A382837/a382837.pdf)

The same OEIS entry asks a separate question about infinitely many pairs a prescribed even distance apart. The catalogue entry `oeis-a382837` already carries @KoaOkano’s solution of that even-gap statement. Its earlier credit and the unregistered positive-density question concern distinct quantifiers and propositions. The density result gives no exact numerical value for $d$. [Even-gap proof PR 20036](https://github.com/lefttosolve2/open-math-agents/pull/20036)

## Kernel evidence

Hosted Lean 4.33.1 accepted both unconditional declarations at commit `4b90452ca3da6f12dc4b660da07393cc4907947c` in run 47277324819. All 36 source modules and the 147-declaration audit exited successfully. The receipt SHA-256 is `c14b3cbbe62a967d34ca5e688af3c2b3de16c624e32e88d9f6bb44ce5c80cc72`. The type and axiom reports for the positive result appear at lines 330–331 of the generated audit. Lean lists only `propext`, `Classical.choice` and `Quot.sound`. The downloaded receipt records `full_target_proved = true` and `positive_density_proved = true`. It classifies this as an unregistered research kernel check. Official checker execution, statement registration and canonical acceptance each remain false in that receipt. [Successful kernel run](https://github.com/tharunekam/math-work/actions/runs/47277324819)
