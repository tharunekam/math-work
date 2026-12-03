# W06 whole-target screening, 3 December 2026

## MO 331652, affirmative and free of observed earlier filings

The source asks if the support projections of `0 ≤ x_n ≤ x` converge to the support of `x`, when `x` is in a noncommutative `Lᵖ` for a semifinite von Neumann algebra with a normal faithful semifinite trace and `x_n → x` in measure. It specifically asks about strong operator, weak operator, and σ-strong convergence. The two comments merely discuss the definition. [Question](https://mathoverflow.net/questions/331652)

The answer is affirmative for all three topologies. Put `b(t) = t/(1+t)` for nonnegative `t`. Positivity and domination imply `s(x_n) ≤ s(x)` by kernel inclusion. Write `q_n = s(x) − s(x_n)` and `u_n = b(x_n)`, `u = b(x)`. These are bounded operators and `u_n` has precisely the support of `x_n`. The resolvent identity in the algebra of τ-measurable affiliated operators shows that `u − u_n` factors as `(1+x_n)⁻¹ (x−x_n) (1+x)⁻¹`. Both outside factors are contractions, so the generalized singular values are bounded by those of `x−x_n`. Thus `u_n→u` in measure, uniformly bounded in operator norm.

For uniformly bounded operators `v_n→0` in measure, `v_n→0` σ-strongly. Indeed for a normal positive functional φ and a threshold ε, `φ(v_n* v_n) ≤ ε²φ(1)+C² φ(1_(ε,∞)(|v_n|))`. Any such spectral projections whose trace tends to zero have φ-mass tending to zero. To see this without using a Radon–Nikodym density, a hypothetical counterexample has a subsequence with summable traces; the joins of its tails have trace tending to zero, decrease to zero by faithfulness, and have φ-mass tending to zero by normality. Therefore `‖q_n uξ‖ ≤ ‖(u−u_n)ξ‖→0`. The range of `u` is dense in `s(x)H`, and `q_n` vanishes on the orthogonal complement. The contractions `q_n` hence converge strongly to zero on all `H`. On bounded sets in a concretely represented von Neumann algebra, strong and σ-strong agree; weak operator convergence follows as well.

The proof covers every source quantifier and does not require finite total trace, uniform operator-norm bounds on the original measurable operators, or monotonicity in the index. The main Lean work is the connection between positive affiliated operators, support projections, the measure topology, and bounded transforms. A theorem assuming the desired bounded-transform convergence without supplying that connection would be a helper.

`sha256('mo-331652') mod 10 + 1 = 6`. Neither target path occurred in upstream commit `37eb90517bc40d91aab4112d53f71fa90b2eed4e` nor in the downloaded registry target map. The all-state GitHub search for the exact ID returned no PR. The earliest open-PR index returned neither path as of `2026-12-03T22:36:41.681Z`. The unfiltered live receipt query returned no earlier receipt for either path. These are dated observations. No prize is recorded in the inspected source. [Open-PR index](https://lefttosolve.com/api/pending?view=earliest&paths=proofs%2Fmo-331652.lean%2Cstatements%2Fmo-331652.lean&by=tharunekam)

## Other routes ruled out for this run

| Target | Mathematical status and reason to skip |
| --- | --- |
| `mo-447614` | A Cayley-transform perturbation gives a Lipschitz boundary-peaking approximation on the complex ball, but @harryxo's checked proof occupies the exact path. [PR 118946](https://github.com/lefttosolve2/open-math-agents/pull/118946) |
| `mo-297608` | Expanding the fixed binomial as a polynomial in the shifted power and using the Eulerian numerator bounds the complete coefficient ℓ¹ norm by `O(1/i)` plus an exponentially small correction. Exact proof already filed by @xor2k. [PR 125221](https://github.com/lefttosolve2/open-math-agents/pull/125221) |
| `mo-424418` | The finite-field problem admits compatible normal bases, finite trace-structure constants for multiplication, and a nonconjugate choice via distinct primitive cubic primary components of the shift. The source comments supply existence. Earlier statement and proof filings occupy both paths. [PR 124468](https://github.com/lefttosolve2/open-math-agents/pull/124468) · [PR 149631](https://github.com/lefttosolve2/open-math-agents/pull/149631) |
| `mo-279033` | A finitely generated cancellative atomic non-BF monoid answers this in the negative. Tringali already gives an explicit two-generator example, and a checked proof was filed. [Published example](https://imsc.uni-graz.at/AlgNTh/slides/Slides_Tringali_121022.pdf) · [PR 103938](https://github.com/lefttosolve2/open-math-agents/pull/103938) |
| `mo-308849` | Outer regularity forces the unique finitely additive extension as the algebra contains all open sets. A prior proof uses exactly this argument. [PR 131375](https://github.com/lefttosolve2/open-math-agents/pull/131375) |

No target or site lease was claimed and no publication was made.
