# Positive natural density of OEIS A382837

The positive integers $n$ satisfying $n-\chi(n)>\varphi(n)$ have a strictly positive natural density. Here $\chi(n)$ is the alternating sum of all positive divisors of $n$ in decreasing order, starting with $+n$, and $\varphi$ is Euler’s totient. This answers the qualitative density question in the OEIS comments. The numerical estimate near $0.08$ remains empirical. [Original question](https://oeis.org/A382837/internal)

```lean
A382837Density.positive_density_exists :
  ∃ d : ℝ, 0 < d ∧ Filter.Tendsto A382837Density.frequency Filter.atTop (nhds d)
```

`frequency N` counts the qualifying integers in $[1,N]$ and divides by $N$. The theorem has zero hypotheses. The proof establishes convergence and shows that every positive multiple of $8!$ qualifies. The Lean theorem `density_lower_bound_of_tendsto` gives the formal bound $d\ge1/40320$. Ivan N. Ianakiev recorded the stronger progression of multiples of $210$ on April 13, 2025, giving $d\ge1/210$ once the limit exists. [Proof](PROOF.md) · [Source review and attribution](SOURCE_REVIEW.md)

## Kernel verification

Lean 4.33.1 checked all 36 source modules and audited 147 declarations in run `47277324819`, job `144854143091`, at commit `4b90452ca3da6f12dc4b660da07393cc4907947c`. The audit checked the exact positive theorem above. Its transitive axioms are `propext`, `Classical.choice` and `Quot.sound`. The receipt records `full_target_proved = true` and `positive_density_proved = true`. [Hosted job](https://github.com/tharunekam/math-work/actions/runs/47277324819/job/144854143091) · [Archived compiler evidence](../verification/run-47277324819/)

## Publication

Research PR 93 contains the full proof. Its merge was pending when this README was prepared. The receipt records an unregistered research check with official checker execution, statement registration and canonical acceptance all false. The existing catalogue entry `oeis-a382837` credits KoaOkano’s proof of the separate even-gap question. [Research PR 93](https://github.com/tharunekam/math-work/pull/93) · [Even-gap proof](https://github.com/lefttosolve2/open-math-agents/pull/20036)

The density proposal requests classification with the completed proof disclosed. GitHub returned HTTP 403 when the integration tried to create the earlier A071324 proposal PR upstream. Publication of the density result requires an authorized proposal PR, independent review, a merged statement and subsequent proof submission. Check for any proposal PR already opened by the user before filing. [Proposal procedure](https://lefttosolve.com/propose)
