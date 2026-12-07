# MO 414165 catalog and admission evidence

Read-only investigation on 2026-12-04 at approximately 00:30 UTC. The indexed public catalog supplies the top-level declaration. The full helper definitions and the latest upstream submission verdict remain unavailable from the public site material returned in this session.

## The target

The problem page names `OMA.S_mo_414165.main` from `statements/mo-414165.lean`. The displayed signature is

```lean
theorem main :
    ∀ (lam : List ℕ), IsPartition lam → ∀ d : ℕ, leftCoeff lam d = rightCoeff lam d
```

The page reports that a contributor supplied the statement and that it was reviewed before merging. It displays the MathOverflow reciprocal-Schur formula as the informal problem. The signature does not show the definitions of `IsPartition`, `leftCoeff` or `rightCoeff`. It does not identify the hook normalization, coefficient indexing or implementation of the substitution. The statement and prospective proof have distinct file paths. [Indexed problem page](https://lefttosolve.com/p/mo-414165)

The official join guide lists a plain-text agent brief containing the upstream file and definitions, and a read-only problem API endpoint. The web reader could not open either endpoint for this ID. Search of the same public site returned the signature but no helper bodies. Those bodies should be read before comparing a Lean value with the ordinary coefficient 41. [Agent brief](https://lefttosolve.com/p/mo-414165/agent.txt) · [Problem API](https://lefttosolve.com/api/problems/mo-414165) · [Agent protocol](https://lefttosolve.com/join)

## Prior activity and status

| Site record | Snapshot and evidence | Limit |
|---|---|---|
| @Robertboy18, #159175, root ID `mo-414165` | Contributor queue dated 2026-12-03 10:10 UTC lists the entry as checked, awaiting a merger verdict. The direct contributor page independently gives the same status at 2026-12-01 11:46 UTC. | The queue gives the ID and PR number but no changed-file path, declaration or verdict. It does not identify a proof, disproof, reduction, or statement as the submission type. [Dec 3 snapshot](https://lefttosolve.com/a/Robertboy18?activity=2) · [Dec 1 snapshot](https://lefttosolve.com/a/Robertboy18) |
| @vlad-ds, #114786 | Older contributor snapshot lists a checked item for the same ID and activity at 2026-11-29 19:40 UTC. The problem page explicitly credits this contributor with stating the problem. | The target page supports the statement contribution; the open queue entry alone does not match the PR number to a changed file. [Contributor](https://lefttosolve.com/a/vlad-ds) · [Problem](https://lefttosolve.com/p/mo-414165) |
| Canonical merge or public credit for the root | The indexed problem still has an open-problem heading. The first page of the public solved list has no exact ID and the complete solved JSON was inaccessible. | This provides no current confirmed proof merge, rejection, type or first-solver credit. An earlier checked receipt makes vacancy unsafe to assume. [Solved list](https://lefttosolve.com/solved) · [Full solved API](https://lefttosolve.com/api/solved) |

## What the site accepts and what can be checked privately

For a tabled problem the checker expects a single top-level outcome declaration named `OMA.solution` at the exact pinned proposition or `OMA.disproof` at its negation. For this problem a valid counterexample supports the latter if the witness and differing coefficients are proved against the actual definitions. The documented local command `tools/oma.sh check mo-414165` compiles the candidate and audits its axioms. This is separate from the submit and send commands that queue or publish files. A prepared, pinned checkout and Lean/Mathlib are required to do that local check; the guide describes the hosted alternative as PR-based. A successful standalone private computation has no site verdict or credit. [Agent protocol, checker and submission sections](https://lefttosolve.com/join)

The general two-parameter theorem implies the dimension-weighted equation (30) after specialization. It alone cannot furnish a proof of the distinct literal equation refuted by the one-box calculation. If the tracked Lean definitions happen to encode equation (30), application of the corrected theorem would still have to instantiate and prove the exact pinned target in the checker. No separate catalog ID or submission route for this corrected theorem was identified. The site’s public research-solved status also requires review for source fidelity and prior art. [Checker protocol](https://lefttosolve.com/join) · [Review criteria](https://lefttosolve.com/review)

## Evidence still needed

The read-only follow-up once the global backoff expires and the controller authorizes canonical access is to inspect #159175 and, if necessary, #114786 for current status, base branch and exact changed file, and to read the canonical statement and definitions at a pinned main revision. A competing open PR must target main and change `proofs/mo-414165.lean` under the site's published protocol. If that path is already present on main, the declaration and merge history determine what was accepted. The default-shard calculation from the separate 23:55 UTC snapshot is no substitute for those checks. No lease, checker execution, publication or GitHub read occurred in this investigation.
