# A275656 H1: read-only admission

**No admission blocker was found at the recorded snapshots.** The registered finite leaf `oeis-a275656.R1.H1` belongs to w08 and has a concrete finite proof route. This review creates no ownership. The controller still holds A267861 in CONTROL568 and must preserve or resolve that work, release its exact target, refresh availability, and complete the original fenced take before assigning A275656 proof development.

## Literal statement and immutable sources

Fresh main was `0359fcdc807047ee0eda3b5c83418506e3ac8874`. Both source files were also read at frozen official-checker commit `e191f84ed55c2358d609a1160837cbc1397e06bd`; their full bytes and Git blobs match current main.

| Exact file | Git blob | SHA-256 |
|---|---|---|
| `reductions/oeis-a275656.R1.lean` | `09b71544e25514078575e140b5f17aac66acd2fd` | `aa728e0cac2aa08c9b96611a0c7d547af5e23df3eb12f0a6f02d8582508381c1` |
| `statements/oeis-a275656.lean` | `442aa152831527e61c04486d538399adb43536d7` | `146728d0c0647478db5504c2edd53196700b90708fb706e6a86b6372b32fcc95` |

The exact H1 is:

```lean
∀ n : ℕ, n ≤ 200 →
  (0 < n →
    ∃ k x y z : ℕ,
      x ≤ y ∧ y ≤ z ∧
      4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = n)
```

All witnesses are natural numbers and may be zero. Both ordering conditions must be proved. The n=0 case is vacuous. The import is `OMAReductions.R_oeis_a275656_R1`, the full target is `_root_.OMA.R_oeis_a275656_R1.H1`, and the exact proof path would be `proofs/oeis-a275656.R1.H1.lean`. H2, concerning n>200, and the unrestricted parent remain separate. The parent contains its existing `sorry`; any later H1 proof must avoid relying on that parent theorem.

The reduction credits **@dogaozden** and already calls H1 a finite computation checked case by case. The parent attributes the conjecture to **Zhi-Wei Sun, August 4, 2016**. Preserve both attributions and the existing finite-verification statement. This is a possible integration of the registered finite leaf; no mathematical novelty or recovered earlier kernel certificate is claimed.

## Closure, competitors, annotations and ownership

The complete cached proof/reduction inventory at `8f25765fb90e6a449159638d3082a1cd62b03583` contains only this family's original R1 reduction. Three complete bounded comparisons carry it to the fresh main, with 142, 245 and 130 changed filenames, respectively, and no A275656 family changes. There is no exact or ancestor proof and no descendant reduction that could close H1 compositionally. The complete filename evidence is saved in `COMPARISON_FILES.json`.

The same-repository all-state family, exact-target and canonical-head PR searches each returned zero results. The canonical proof ref returned HTTP404. All three currently returned open PRs targeting main were checked across their complete paginated filename lists: PR126 has 1 file, PR120 has 368, and PR104 has 1. None changes this family. Full observations are in `REMOTE_OBSERVATIONS.json`.

The OEIS parent is registered in `data/extra2.json`; it is outside the separate `data/catalog.json` collection. The unchanged status-overrides, settled-elsewhere, cleared-elsewhere and placeholder data contain no family annotation. Admission data and official checker/check-proof files are unchanged through the comparison chain. The earlier operational cache-ordering changes retain their separate review; the new operational changes are limited to `tests/test_group_commits.py` and `tools/git_merge.sh`.

CONTROL568 is the controller-authenticated snapshot at commit `5b9ef6d4f7115746833c9194dd0823f9de0a102b`, blob `fd67d06897c8ae7d47b8497178db390d0509a297`, updated `2026-11-30T11:20:30.858821Z`. Its bytes were checked locally against the original proposal's recorded digest. It has no A275656 record or assignment override. The w08 generation-5 lease still holds A267861. This is a timestamped availability observation, not a live target claim.

The exact target hash is `a74972637298f47370bf1525d986b71ac4e2abfce0151090791d246401c89db3`; SHA-256 modulo ten assigns w08. Its canonical publication branch is `math-fleet/proof/a74972637298f47370bf1525d986b71ac4e2abfce0151090791d246401c89db3`.

## Concrete route after a proper claim

For n≤200, nonnegativity gives 4^k≤200 and z²≤200, hence k≤3 and z≤14. Together with x≤y≤z, this leaves a complete box of 2,720 tuples. The earlier bounded triage's ephemeral exact-integer diagnostic covered all 200 positive inputs; it saved no witness certificate or proof. A subsequent owner can select an explicit quadruple for each n=1,…,200 and prove every arithmetic equality and ordering condition with trusted Lean arithmetic tactics, retaining n=0 as a vacuous branch.

This admission produced no proof source, witness certificate, runtime result, target claim or remote mutation. Before any development, the controller must refresh main, pending exact competitors and CONTROL, reconcile its current A267861 ownership, and obtain the new exact-target fence. Official checker acceptance and independent source review remain required later.
