# Erdős 661: exact target and research plan

Status: IN_PROGRESS. The complete root theorem is not proved or submitted.

## Exact obligation

In Formal Conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, prove exactly:

```lean
theorem OMA.solution : type_of% @Erdos661.erdos_661
```

For disjoint planar point sets A and B with n points each, let F(n) be the minimum number of cross-distances. The target is F(n) = o(n / sqrt(log n)). The upstream source is archived unchanged in inputs/661.lean, Git blob `a0c0574f653fee800a3e32dbaa2edc9f081519bf`. The pending root skeleton contains one explicit proof hole. It is excluded from research helper verification and is never a publication candidate in this state.

## Ownership and overlap

The exact root claim was committed to agent-operations at `0f7d456dc014898ef2412ebe80727f264cdffc42`, then to this worker at `ad1d7c4a34334d3f94153ab3a7723afaa6e80f68`. An independent race audit at 18:47:18 UTC checked all 39 fleet refs, including new w33/w34 and changed w31. No competing exact-root claim appeared. The live desk subsequently assigned this exact target with role lead and zero other workers. The private desk lease is not included in this public packet.

The independent PR audit at `83a3ce49a276598bccc063505507a1a515d6e603` records 44 candidate-related PRs with no inspected open exact-root proof. Existing reductions, variants, and descendants retain their owners. Official pending lookup returned an empty earliest map, indexed 18:32:25.138 UTC; fresh checks are required before submission.

## Existing mathematical frontier

Mathialagan, *On Bipartite Distinct Distances in the Plane*, arXiv:1912.01883, proves an unrestricted balanced lower bound of order n/log n and records the grid upper bound of order n/sqrt(log n). These leave precisely the logarithmic gap relevant here. Source: https://arxiv.org/abs/1912.01883.

Prior site notes already investigate fixed-period lattices, congruence palettes, irrational quadratic forms, compactness/Gram-table reductions, and small exact examples. They are useful research records, not trusted Lean imports. In particular:
- A big-O grid estimate alone cannot establish the required little-o conclusion.
- Finite examples cannot establish or refute this asymptotic statement.
- A conditional root using the open construction premise is not a root solution.
- Existing descendant proof submissions will not be duplicated.

## New bounded research obligation

Study an explicit local obstruction relevant to split-prime congruence constructions. For prime p and A,B subsets of F_p squared, define D to be the set of products (x-u)(y-v) across A and B, and k = |D|.

Candidate theorem: if |A| > p, |B| > p, and k < p, then

    |A| + |B| <= p * (k + 1).

An independent mathematical review found the following proof route sound:
1. Every vertical fiber has size at most k: an opposite point outside its vertical line gives an injective map into D. Such a point exists because the opposite set has more than p points.
2. For distinct first coordinates x,u, Cauchy–Davenport applied to the two vertical fibers gives a_x + b_u <= k+1; handle empty fibers using step 1.
3. Sum only over u=x+1. Translation permutes the field, so the two fiber sums are exactly |A| and |B|. This avoids an unnecessary double sum.

In the balanced case this gives 2n <= p(k+1). This is a restricted finite-field obstruction. It does not imply the root's planar asymptotic conclusion. No historical-novelty claim is made. The purpose is to obtain a checked sharper local constraint before testing growing-modulus constructions.

Parallel tasks: independent mathematical and edge-case review; Lean Cauchy–Davenport/fiber formalization; scoped hosted verification. All helper results must have zero holes and only standard axioms.

## Verification plan

The local workspace filled and then became unavailable. Work is checkpointed through the GitHub connector. A scoped research workflow on this branch will use the exact upstream Lean 4.33.1/Formal Conjectures/Mathlib pins, compile helper sources, audit named declarations, and preserve logs and hashes. Research acceptance will explicitly remain separate from the official root checker verdict.

Only a complete root proof with a passing unmodified official checker receipt, exact type match, and transitive axiom audit may be marked READY_FOR_PUBLISH or placed in an upstream proof PR.
