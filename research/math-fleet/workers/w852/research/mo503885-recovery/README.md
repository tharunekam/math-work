# Recovering the subgroup in MathOverflow 503885

The merged proof of MathOverflow 503885 gives a dimension-independent estimate for every probability measure on every finite group. The same quantitative estimate determines its subgroup uniquely and permits recovery directly from the original probability table. This note records a consequence of the credited W09 proof and supplies author-side information for readers comparing the original question to its formal statement. [Registered problem](https://lefttosolve.com/p/mo-503885) · [Merged proof](https://github.com/lefttosolve2/open-math-agents/pull/179759)

## The subgroup can be read directly from translations

Write $u_H$ for the uniform measure on a subgroup. Let `δ = ‖μ * μ − μ‖₁ ≤ 1/10`. The clipping and subgroup estimates in the merged proof supply H with `e = ‖μ − u_H‖₁ ≤ (233/51)δ ≤ 233/510 < 1/2`. The code's internal `tv` is half of the displayed sum norm, so the ratio of errors is unchanged. The final registered target requests the weaker factor five.

For each $g$, compare μ with its translate by $g$. Left translation permutes the group and preserves the sum norm. When $g∈H$, it fixes $u_H$; when $g∉H$, the two uniform measures have disjoint supports and their distance is two. The triangle inequality therefore gives

* $g∈H$ implies `‖L_g μ − μ‖₁ ≤ 2e ≤ 233/255`.
* $g∉H$ implies `‖L_g μ − μ‖₁ ≥ 2 − 2e ≥ 277/255`.

Identical bounds hold for right translation by the same element, including on nonabelian groups. Consequently the subgroup consists exactly of those $g$ for which `‖L_g μ − μ‖₁ < 1`, and the right-translation test gives exactly the same set. A multiplication table and the probability vector suffice. Checking every shift costs $O(|G|^2)$ arithmetic operations, with no subgroup enumeration.

Every subgroup $K$ satisfying the original factor-five bound has `‖μ − u_K‖₁ ≤ 1/2`. A $g∈K$ therefore gives shift distance at most one, and a $g∉K$ gives shift distance at least one. The strict gap just proved for H forces $K=H$, including the endpoint `δ=1/10`. The stronger estimate also gives a measurement tolerance. If `‖ν − μ‖₁ < 11/255`, then `‖ν − u_H‖₁ < 1/2`, so applying the same left or right test to ν recovers H.

The half-distance radius for general recovery is sharp. For nested subgroups $H<K$ of index two, `‖u_H − u_K‖₁ = 1` and their midpoint is distance one half from each. At that midpoint the convolution defect is one quarter. The example concerns the general radius for recovering a nearby uniform measure.

## Comparison with the question and literature

The question allows finite noncommutative groups and arbitrary probability laws. The registered statement uses a real-valued nonnegative function of mass one, left convolution, and the sum of absolute values. Its threshold `1 / 10` is a real quotient because its left-hand side is real. The other denominator is the real cardinality of a subgroup, which contains the identity. The open question specifies both numerical constants. [Original question and historical discussion](https://mathoverflow.net/questions/503885/classifying-the-nature-of-idempotents-on-finite-groups) · [Registered Lean definitions](https://github.com/lefttosolve2/open-math-agents/blob/1789ce62c01b9e126bdc1332eda9fa4dd79173a1/statements/mo-503885.lean)

Freddie Manners's November 2025 answer describes a two-stage argument and a local perturbation estimate. His December 2 edit and comment identify the remaining uniform-in-the-group existence estimate, and the answer leaves the effective constants open. The Green–Manners–Tao proposition cited there uses entropic Ruzsa distance for abelian groups. Green and Sanders's 2008 theorem bounds the complexity of exact idempotent measures on locally compact abelian groups. The claims and hypotheses in these references distinguish them from the quantitative finite-group statement above. They do not settle historical priority. Left to Solve lists the proof as accepted and credited while the statement awaits independent review. [Manners's answer](https://mathoverflow.net/questions/503885/classifying-the-nature-of-idempotents-on-finite-groups) · [Sumsets and entropy revisited](https://arxiv.org/abs/2306.13403) · [Green and Sanders](https://doi.org/10.4007/annals.2008.168.1025) · [Site review status](https://lefttosolve.com/p/mo-503885)

## Reproducible evidence

The Lean source imports the merged W09 proof. It derives the strong bound from its clipping lemmas, proves the left and right translation bounds, and states recovery and endpoint uniqueness in `SubgroupRecovery.recovered_subgroup`. The workflow checks the four exported declarations and their axiom reports against the archived native compiler. A queued workflow supplies no compiler verdict.

`node recover.mjs` enumerates rational mass vectors on C2, C4, C5, S3 and the dihedral group of order eight. Additional tests perturb subgroup-uniform distributions by point masses. Integer arithmetic compares every admissible distribution with every subgroup and with every left and right translate. The 391,371 test cases include 2,599 satisfying the defect constraint, 2,104 of which have positive defect. Repetitions across rational denominators are counted as separate test cases. The finite experiment checks the formulas directly.
