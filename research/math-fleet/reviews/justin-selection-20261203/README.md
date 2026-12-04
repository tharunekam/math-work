# Justin Prize selection audit and independent handoff

Observed December 3, 2026 UTC. User source: https://www.hejustinsun.com/prize/problems.

## Actual outcome

No complete problem was solved or Lean-verified, no proof PR was opened, and no award was claimed. This is a source, scope, and prior-work audit. It is not a prize submission or a claim on a mathematical target.

The official live browser page showed 1,072 entries. The audit scanned the complete index, all eleven catalog volumes, and 462 open awards PRs. It identified 109 solved/no-Lean entries without their JSP identifier in those open PRs; this was only a preliminary filter. All ten such entries hashing to w05 had prior closed submissions, many with substantial full Lean developments. Additional independent source checks excluded seven more seemingly easy candidates.

## Ownership

At control revision 1565, all ten registered worker leases were unexpired. Another Justin research session acquired w05 at 2026-12-03T23:55:40.347877Z, generation 16. This review session did not acquire a worker or target lease. It has not overwritten w05 STATE.json, proof files, or research records. This isolated branch preserves review findings for the active owner.

Live control snapshot: https://github.com/tharunekam/math-work/blob/e59e91d4dfbafb9aea16251316592fe0c6745a13/research/math-fleet/CONTROL.json

The attempted compare-and-swap acquisitions did not land. A normal Git transport attempt also failed because the CLI had no write authentication. Every uncertain operation was read back. A subsequent planner invocation correctly returned busy for the other live w05 owner. No force push or replacement of that owner's state was attempted.

## Read these files

- CATALOG_AUDIT.md — catalog counts, scope traps, and excluded candidates.
- INDEPENDENT_SOURCE_REVIEW.md — seven candidate source/priority audits.
- JSP000899_SCOPE_AND_PRIOR_WORK.md — exact remaining global-distance conjecture, known solved variant, wrong awards mappings, and submission checks.
- catalog-status.csv — factual snapshot of all 1,072 index entries, with original catalog URLs.
- status.json — machine-readable outcome and ownership checkpoint.
- SUBMISSION_REQUIREMENTS.md — applicable Justin routes and evidence gates.

## Provisional mathematical candidate

JSP-000899 corresponds to Erdős 1082 part (i): every finite planar point set with no three collinear determines at least floor(n/2) distinct GLOBAL positive distances. A finite exact counterexample would settle it. The familiar eight-point construction disproves only the stronger pinned-distance version, already known and formalized; it does not settle the catalog target.

The official current formal statement remains open. No exact root proof or matching open exact-prefix PR was returned by the recorded upstream checks. However, substantial merged reduction work and a public computational research project exist. Therefore this audit does not certify that nobody else is working on the problem or that first-contributor eligibility is clear. No computational counterexample search, proof development, or formalization of this target was started.

## Concrete continuation for the active owner

Read live CONTROL and the owner's current STATE first. Use the exclusion list to avoid repeating crowded finite examples, wrong JSP/Erdős mappings, omitted quantifiers, and administratively closed third-party registrations. Admit a target only after its exact full statement and live duplication checks pass. Preserve the original mathematical authorship when selecting a formalization contribution. Do not submit this audit as a proof or mark it publisher-ready.

If the active owner selects JSP-000899, the next unresolved admission step is an explicit review of current external work and exact upstream descendants. A negative solution would require n distinct exact planar points, a nonzero determinant for every triple, and a global distance palette of size d with 2d+2 <= n. Numerical near-equalities are not an exact certificate. A positive solution must cover every finite set without additional hypotheses.
