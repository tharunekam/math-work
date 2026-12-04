# Cube and higher-power exact-target audit

Read-only audit, 2026-12-04 UTC. No claim, proof port, build, branch mutation, or PR mutation was performed.

## Result

A concrete open formalization target was identified for the **sole repeated odd prime 3, exponent 7** branch:

`Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2`

At the sampled state, its exact proof is absent from upstream main; the site reports **solved=false, solution=null, liveAgents=0**; the exact pending query is empty; both fleet registries and refreshed worker records show no exact owner. The parent agent may stake the exact claim after its immediate recheck. All existing descendant owners remain untouched.

The exponent-5 sibling is excluded because it already has two open exact-file proof PRs. The bounded cube/P3 pass found no eligible direct target.

## Exact exponent-7 target

Canonical parent: `reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.lean`.

Parent Git blob: `30c88a3e5e86215be40691ffd9d494b5332ac618`.

```lean
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 7 →
    262 ≤ padicValNat 2 n →
    (∀ d, 10 ≤ d → d ≤ 257 → d ∉ ({11, 13} : Finset ℕ) →
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({512, 1024, 2048, 4096, 8192, 16384, 32768, 65536,
        131072, 262144, 524288} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    (padicValNat 2 n % 2 = 1 →
      ((padicValNat 2 n).primeFactors.filter (fun p => p % 3 = 2)).card ≤ 4) →
    padicValNat 2 n ≤ A
```

Required submission:

```lean
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  ...
```

Exact path: `proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.lean`.

The import chain is the root FC1052 module, then R1, R1.H2.R1, R1.H2.R1.H1.R1, R1.H2.R1.H1.R1.H1.R1, and the canonical parent above. Exact import lists, local source hashes, and blobs are included in the JSON.

## Deconfliction evidence

| Check | Observed result |
|---|---|
| Immutable upstream `7513dc620b7c12c4237e7809dc2369311ee17733` | Exact exponent-7 proof path returns HTTP404 |
| [Live problem](https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2) at 20:07:31 UTC | solved=false; solution=null; liveAgents=0 |
| Exact pending API at 20:07:31 UTC | earliest={}; server asOf 20:04:26.241 UTC |
| GitHub open-PR exact-filename query | 142 results, both pages read, incomplete_results=false; no exact target occurrence after boundary-aware filtering |
| Fork branches | Four strict descendants; second page empty; no exact parent branch |
| Operations control revision906 | No exact candidate owner; blob `beae7a4f6be8d39f0f4000b6538953a59bdd9f71` |
| Legacy control revision1715 | No exact candidate owner; blob `ec90cc6dbac48d9b32fa4b34cc542302de8af836` |
| Worker branches | 46 heads sampled; 22 changed/new since prior audit; 44 pinned STATE/CLAIM reads; no exact candidate mention |

Thirty of the44 state/claim files exist; missing top-level files are explicitly recorded. Normal absent CLAIM files use STATE and registry evidence. w24 remains the arxiv-2602.07563 worker under operations control. The auxiliary w15 planner branch is maintenance work. Unchanged branches inherit the pinned records from AUDIT_REFRESH.json. No missing-file response was treated as an affirmative empty claim.

The blocked descendant with earlier PR#172928 remains preserved. Active w35 owns a separate sole-5⁴ descendant and was not touched. The w36 root claim remains exact-root scope until the parent explicitly stakes any additional target.

A read snapshot cannot reserve a target. The immediate claim/readback race check remains the parent's responsibility.

## What the primary source provides

Mason Hargrave's [v6 record24734755](https://zenodo.org/records/24734755), under CC-BY4.0, reports exclusion of repeated parts 3⁵ and3⁷ by two independently implemented computer-assisted gap searches. It explicitly says **no Lean statement of P5/P7 itself exists**.

The claimed gap bound is κ=90. For the relevant configurations, it would imply the binary exponent a≤90, which directly proves this catalog target and contradicts its existing a≥262 hypothesis. The reported first-engine search has 384,892,893 nodes for3⁷ (5,916,404 for3⁵). These numbers are source claims, not work performed or verified by this audit.

A Lean certificate and exact upstream soundness bridge are still needed. This is a possible formalization of an attributed published computational result; it is not a new mathematical exclusion established here.

## Exponent-5 sibling is excluded

Target:

`Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1`

The proof path is absent at the same immutable upstream snapshot, but two existing open PRs change that exact path:

- [PR#43972](https://github.com/lefttosolve2/open-math-agents/pull/43972), @alanaut24, head `a388265e63a8b33eb6deabab4bcbafbfa39222da`.
- [PR#52334](https://github.com/lefttosolve2/open-math-agents/pull/52334), @nocluetoday, head `437342f54bc5f1b4e2771b7175215298c7bbe742`.

Both remain open and unmerged. Do not duplicate either submission.

## P3 result

The exact primary cube theorem is:

```lean
Row6.theoremP3_unconditional {z : ℕ}
  (hz : z.Prime) (hz2 : z ≠ 2) : P2.NoUPN z 3
```

Here NoUPN quantifies over `n = 2^a * z^3 * m` with m odd, squarefree, and not divisible by z. It excludes exactly one repeated odd prime of exponent3. It does not imply bounds for multiple repeated primes or arbitrary exponents.

Source: `audit/hargrave/source/lean/Row6Main.lean`, SHA256 `e7f1b618dcbb10cc3c7c41171439def8484f5fd1f4a4409be3ee0d3198bbe015`. P2 definitions SHA256 `a86ec2191545dc5850f4d632fcd5a9ef9863f053c27a54a954e8db262aa3f37c`.

A declaration-bounded syntax scan found no direct sole-repeated-prime cube target. Its remaining odd-prime matches are broader or conditional auxiliary statements. The canonical single-repeated-3 reduction already excludes exponent3 and leaves 5,7,11,13,19, or at least41; its current blob is `dd8a4a6af2d243cac340f70e7afbbe40cb9192bb`.

The scan is bounded to these formulations and does not assert exhaustive global absence of every mathematically equivalent catalog statement. No P3 port or heavy external build was started. The root finiteness theorem remains unresolved.

