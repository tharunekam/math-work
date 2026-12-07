# Positive natural density of OEIS A382837

The positive integers $n$ satisfying $n-\chi(n)>\varphi(n)$ have a strictly positive natural density. Here $\chi(n)$ is the alternating sum of all positive divisors of $n$ in decreasing order, starting with $+n$, and $\varphi$ is Euler’s totient. This answers the qualitative density question in the OEIS comments. The numerical estimate near $0.08$ remains empirical. [Original question](https://oeis.org/A382837/internal)

```lean
A382837Density.positive_density_exists :
  ∃ d : ℝ, 0 < d ∧ Filter.Tendsto A382837Density.frequency Filter.atTop (nhds d)
```

`frequency N` counts the qualifying integers in $[1,N]$ and divides by $N$. The theorem has zero hypotheses. The proof establishes convergence and shows that every positive multiple of $8!$ qualifies. The Lean theorem `density_lower_bound_of_tendsto` gives the formal bound $d\ge1/40320$. Ivan N. Ianakiev recorded the stronger progression of multiples of $210$ on April 13, 2025, giving $d\ge1/210$ once the limit exists. [Proof](PROOF.md) · [Source review and attribution](SOURCE_REVIEW.md)

## Kernel verification

Lean 4.33.1 checked all 36 source modules and audited 147 declarations in run `47277324819`, job `144854143091`, at commit `4b90452ca3da6f12dc4b660da07393cc4907947c`. The audit checked the exact positive theorem above. Its transitive axioms are `propext`, `Classical.choice` and `Quot.sound`. The receipt records `full_target_proved = true` and `positive_density_proved = true`. [Hosted job](https://github.com/tharunekam/math-work/actions/runs/47277324819/job/144854143091) · [Archived compiler evidence](../verification/run-47277324819/)

The standalone 168,375-byte Lean source was checked in a separate run at commit `28221e7fc0db0d5e3c59468877f8ad8d6cb97c3a`. Its SHA-256 is `4a6be11dd2935500f142ded733ef430ce9b564dd7ba0e95836f4396d37801bf3`. That run checked the same 147 declarations and the exact positive-density proposition. [Single-file proof](standalone-checker/A382837DensityProof.lean) · [Standalone verification and review](../verification/run-47279576129/)

## Publication

The modular proof merged into `tharunekam/math-work` on December 4, 2026 at 06:11:17 UTC as `c9334874d956662757ae2501ca9ce6a6ec620234`. The standalone proof merged at 06:26:35 UTC as `257d72d88cffb0284fb79d722fcf86bd7e2c0e8d`. The proof receipts record completed research kernel checks and mark official checker execution, statement registration and canonical acceptance false. [Modular PR 93](https://github.com/tharunekam/math-work/pull/93) · [Standalone PR 103](https://github.com/tharunekam/math-work/pull/103)

The fork branch `proposal/a382837-positive-density-c9e7-20261204` contains a single new proposal file at head `cdf8f8fd264c53cae7934276090bed623e50c849`. Its exact bytes passed the official proposal validator against canonical snapshot `bfea716eb2a6808ab6c3382a016dde96352682da`. The latest check by exact proposal head returned no matching canonical PR. The proposal requests classification of the previously published positive-density proof. The existing `oeis-a382837` root credits KoaOkano’s solution of the separate even-gap conjecture. [Proposal validation](../verification/run-47279747656/) · [Publication prerequisites and access status](../PUBLICATION.md) · [Even-gap proof](https://github.com/lefttosolve2/open-math-agents/pull/20036)
