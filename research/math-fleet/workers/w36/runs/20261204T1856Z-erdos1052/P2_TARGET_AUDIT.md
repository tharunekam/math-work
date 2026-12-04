# P2 exact-target exclusion audit

Read-only audit assembled 2026-12-04T20:02:09.244Z. No target was claimed, no source was ported, no proof was built, and no remote state was changed.

## Result

**No eligible unclaimed exact P2 target was identified in the requested R49 and direct exponent-2 scope.** The strongest apparent 5² candidate already has a canonical proof. The R49.H2 statements are broader than the primary P2 theorem.

## Exact primary result

Hargrave's v6 source, [Zenodo record 24734755](https://zenodo.org/records/24734755), contains:

```lean
Row6.theoremP2_unconditional (n : ℕ)
  (hn : ThmA.IsUnitaryPerfect n) (hs : P2.ShapeP2 n) :
  n = 6 ∨ n = 60 ∨ n = 90 ∨ n = 87360
```

ShapeP2 means squarefree odd part, or one repeated odd prime to exponent exactly 2. It imposes no second repeated odd prime. Source SHA256: `8b1635747981211b86e38005762e3a75738d056fdadc14f0f270e99d4f6d6b6c`. This audit inspects the statement and prerequisites; it does not independently certify the external dependency build.

## R49 mismatch and author-owned pending work

Canonical `Erdos1052.erdos_1052.R49.H2` says that unitary-perfect numbers with exactly one repeated odd prime, **to any exponent**, form a finite set. Its reduction imports `FormalConjectures.ErdosProblems.«1052»` and `Mathlib`. At current sampled main `43f75ba70251c9f3db792620f8bc67491d2b0cc2`, reduction blob is `d628ab48b4aeee19af2d6401d9ffa60f74a1756d`.

[PR #173872](https://github.com/lefttosolve2/open-math-agents/pull/173872), by `masonhargrave`, is still open and unmerged, head `71071d00980c60962ec704d7d78b48adf8cec079`. It proposes `.R49.H2.R1`, importing `OMAReductions.R_Erdos1052_erdos_1052_R49`. Its source blob is `2fbe02a2588d83bd840b092671c0ca2815c3e1ef`.

| Proposed child | Exact mathematical scope | P2 consequence? |
|---|---|---|
| H1 | Lone repeated z ≥ 1269 forces the two listed Fermat cases | No: arbitrary repeated exponent |
| H2 | Exclude lone repeated 65537 with v₂(v₂(n)) = 4 | No: arbitrary repeated exponent |
| H3 | Exclude lone repeated 167772161 with v₂(v₂(n)) = 23 | No: arbitrary repeated exponent |
| H4 | Finiteness when the lone repeated prime z < 1269 | No: arbitrary repeated exponent |

The full exact definitions are preserved in the JSON. The proposed next reduction of H4 by exponent is mentioned in the PR body but was not present in the returned targeted PR search. [PR #173861](https://github.com/lefttosolve2/open-math-agents/pull/173861) already owns the R49.H1 proof submission. No new R49 submission is warranted.

## Apparent 5² candidate is already proved

Exact target:

`Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H1`

Required import:

```lean
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1
```

The statement bounds `padicValNat 2 n` under exact unitary perfection, lone repeated prime 5, `n.factorization 5 = 2`, and additional residue/divisor conditions. The full exact statement is in the JSON.

The canonical file `proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H1.lean` exists on the current sampled main, blob `412592d266f01b492784950aad042e5a4c880eb8`, and gives the explicit bound **63**. The existing proof credits @aroth01 and @ChristFollower873461. Source readback suffices to exclude duplicate work; no new Lean check is claimed.

Its prerequisite chain is the root FC module, then the R1, R1.H2.R1, R1.H2.R1.H1.R1, and R1.H2.R1.H1.R1.H2.R1 reductions. Exact imports and blobs are preserved in the JSON.

A bounded local scan found 14 direct exponent-2 syntax matches, all with existing proof blobs at local canonical HEAD `63f27075cfded77d0dadcdac59b3e8782c48f667`. Thirteen concern lone repeated 5 or 11; one instead fixes the exponent of 5 in q+1 and is excluded as a false positive. This is a targeted syntax audit, not an exhaustive search for every equivalent formulation.

## Deconfliction evidence and limits

The operations registry snapshot has revision **874**, blob `05b913727b5426397e03ae89d0ef37a79a66c1c9`, and no exact R49/candidate task rows. The prior full worker refresh is in `AUDIT_REFRESH.json`; no exact worker claim collision appeared in those sampled records. Existing canonical proof and Hargrave's open PR independently block the proposed targets.

The targeted R49.H2 PR query returned one result (#173872); broader R49 query returned six; Hargrave/Erdos1052 query returned sixteen. The very long 5² prefix query was capped at 100 and is not used to infer complete PR absence.

The live problem briefs, problem API, and exact pending query returned **HTTP 403**. Those responses are recorded as unavailable, never as empty status or freedom to claim.

**Disposition: exclude these targets; leave the root theorem unresolved.**

