# Erdős 30 research handoff, 5 December 2026

The original two-sided all-N estimate and the $1,000 problem remain open. The current checkpoint proves in ordinary mathematics that a q-mark Sidon set exists in [1,(q−1)²−4] for every prime power q≥5. Read lower/four-extra-sites.md, lower/bose-primitive-quartic.md and lower/bose-quartic-effective-sieve.md for the construction, literature credit, and effective sieve. The finite cutoff program examined 3,210,380 prime powers. The head-independent prime certificates were replayed for all 49,365 primes; see lower/prime-certificate-replay.json. The extension checker and all 238 certificates appear in lower. The direct gap exceptions are q=7,8,9. Source and qualification are recorded in STATE.json.

## Kernel verification

The pinned compiler is Lean 4.33.1 with Formal Conjectures at 9097e2f90e66d2f6244209cb1c07f7120d17ec53. Run 47486164040 passed the 154-declaration guard at 0ed39b8351ef26aa03b71d2393df70504014844c. Its artifact ID is 15918597572 and the published artifact SHA-256 is 5af1de7b23342871a7909a9b443d296b0f2522f71a459c561592648ad3446a1e. The earlier 133-declaration full independent receipt is committed in ci/run-47484905890. The 222-declaration guard and all associated Lean sources were submitted at da8fc68e46e264def394405bb05da212082f3341; run 47488681795 is in progress. Check source diagnostics and axiom closures before reporting further formally verified results. The final source-level implication is W91.BoseChosenGenerator.interval_of_primitive_point. Its hypotheses include existence of a suitable primitive element on the quartic. The geometric sieve and finite completeness are ordinary and computational arguments.

## Further research

Use the live authoritative registry and legacy guard before beginning new work. Diagnose the ongoing 222-declaration checker, retain proven modules, and continue on the missing all-N lower and upper estimates. The existing proof-submission PR for the exact coin theorem is lefttosolve2/open-math-agents#193210. OEIS A262242 and A263190 already merged, were credited to tharunekam, and have signed certificates on math-work main via PR 217.
