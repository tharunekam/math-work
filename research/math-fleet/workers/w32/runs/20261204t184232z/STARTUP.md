# Worker w32: exact-target audit

Run: `lts-w32-20261204`. Started 2026-12-04 UTC.

## Observed inputs

- Read the canonical `AGENTS.md`, `ORCHESTRATION.md`, and `FLEET_SETUP.md` on `tharunekam/math-work:main`.
- Initial local main: `9c5731bc2f1f8fecbc88b070f1c84a90a4154163`.
- Enumerated 36 `research/math-fleet/*` refs, with numbered worker prefixes through w31. This branch is the next unused integer observed; the initial non-force push is the collision check.
- Read both ownership registries and assigned independent read-only audits of all worker states and open fleet PRs. Mathematical work will be claimed only after exact-target exclusions and a fresh registry read.
- Brave's live prize list was read directly. It lists 56 open prizes. A prize label does not establish that a variant wins the prize or that a candidate is unclaimed.
- The site reports submission delays. Queueing, checker acceptance, and an upstream merge will be recorded separately.
- An independent PR audit observed 50 open upstream PRs by `tharunekam`, no open PRs against the submission fork, and 137 fork branch names. Exact changed-file checks are required because the global upstream open queue is much larger than a single search page.

## Verification environment

Local `git` and Python are usable. Lean, Lake, and Elan are not installed on PATH. An attempted shallow upstream checkout exceeded available workspace disk and was removed; no proof has been checked in this session. The exact upstream checker and a hosted execution route are being inspected. No result will be labelled verified without its actual official receipt.

## Current status

`AUDITING`. No mathematical target claimed, no proof submitted, no completion asserted.

Next: finish deconfliction and cleanup reconciliation; atomically claim an exact available target; preserve exact statement, proof sources, and checker evidence on this branch.
