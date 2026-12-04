# Independent tractability and prior-work audit

Audit date: 2026-12-03 UTC. Research-only. No problem was claimed; no proof was implemented or submitted; no remote files were modified.

## Result

None of JSP-000393, JSP-000356, JSP-000925, JSP-000298, JSP-000346, JSP-000643, or JSP-000358 can responsibly be called a fresh easy complete-formalization target on the evidence inspected. Their catalog `Lean proof: No` flags coexist with substantial previously published proof developments and closed registration PRs. This audit did **not** reproduce those builds and does **not** certify their mathematical correctness or prize eligibility. Their existence is sufficient to flag priority and duplication conflicts.

## Primary three candidates

### JSP-000393 = Erdős 485

Original problem: for a polynomial with exactly k nonzero coefficients, does the minimum support size of its square tend to infinity with k? The historical original allows complex coefficients; rational coefficients alone do not establish the literal original domain.

- Schinzel (1987), opening paragraph and Theorem 1, printed p.55: https://matwbn.icm.edu.pl/ksiazki/aa/aa49/aa4916.pdf
- Original problem: https://www.erdosproblems.com/485
- plby fixed source: https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos485.lean
- The inspected assembly theorem states `Tendsto f atTop atTop` for a minimum over rational polynomials and imports `ErdosProblems.Erdos485.Schinzel`. It is not merely a finite 13-term example, but its root file does not itself settle the complex-domain issue.
- PR368 supplies a purported full characteristic-zero-field and complex-minimum completion plus a sparse-square family, rather than just one finite polynomial:
  https://github.com/TheJustinSunPrize/awards/pull/368
- Selected complete file:
  https://github.com/ketianzhang1-lang/jsp-000301-lean/blob/aa1ed1bac2eb0c1ec33723ff802ff3b9b6c02ee8/JSP000393General.lean
- Declared target: `JSP000393General.complex_original`.
- PR368 was closed for downstream packaging/non-authorship of the core algebraic reduction and identity/architecture concerns. Its closure is not evidence that no prior complete proof exists, and does not establish mathematical rejection.
- Further records: PR5445,1298,3954,2745,921,1770. Some finite/example or mismapped submissions should not be confused with a full result.

### JSP-000356 = Erdős 437

Exact scope is asymptotic, not an arbitrary sequence of squares: for every epsilon>0 and all sufficiently large cutoffs x, construct strictly increasing positive integers <=x with more than x^(1-epsilon) square prefix products. Companion density-zero upper-bound scope is discussed by prior submitters.

- Source paper: Hung M. Bui, Kyle Pratt, Alexandru Zaharescu, *A problem of Erdős–Graham–Granville–Selfridge on integral points on hyperelliptic curves*, Math. Proc. Camb. Phil. Soc. 176 (2024), 309–323.
  https://doi.org/10.1017/S0305004123000488
- Original: https://www.erdosproblems.com/437
- Inspected plby source:
  https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos437.lean
- The file explicitly defines positive-answer quantifiers, square-prefix count, admissibility, factorization parity, a finite linear-algebra square-subproduct lemma, ordered square-block packing, and a prime-product reservoir. It imports `PrimeNumberTheoremAnd.Consequences`. It is substantial proof code, not an obvious one-line placeholder.
- PR174:
  https://github.com/TheJustinSunPrize/awards/pull/174
- Proof pin:
  https://github.com/peilinliu66-dev/awards/tree/98db5762a7d24d11445764ca9f6f7fcc310b2320/submissions/jsp-000356-peilinliu66dev
- Declared target: `JSP356.erdos_437_real`.
- Closed for proof-repository architecture/identity rather than a reported mathematical defect. Its claimed complete proof should not be duplicated under new authorship.
- Further PRs: 5442,1427,4575,3957,2733,2613,1763,1086. A finite sequence such as (4,16,256) does not settle the asymptotic target.

### JSP-000925 = Erdős 1114

Full original scope covers equally spaced real zeros of an arbitrary-degree real polynomial and monotonicity of consecutive derivative-root gaps, with symmetry and the equal central mirror pair treated properly.

- Original: https://www.erdosproblems.com/1114
- Lorch (1976), introduction printed p.293:
  https://real-j.mtak.hu/7424/1/MTA_ActaMathHung_27.pdf
- plby assembly:
  https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos1114.lean
- PR342:
  https://github.com/TheJustinSunPrize/awards/pull/342
- Prior submission distinguishes the upstream non-strict theorem with stipulated derivative-root selector from its added strictness, Rolle-existence, and uniqueness statements.
- Selected full file:
  https://github.com/ketianzhang1-lang/jsp-000301-lean/blob/7b545f0e021b06d434654b17881c11819f3ff1b7/projects/jsp-000925-strict/JSP000925Strict.lean
- Declared target: `JSP000925Strict.exists_unique_strict_gaps`.
- It links exact public build/kernel/axiom logs, including Actions run35168402594 at the proof commit. This audit read those references but did not independently rerun them.
- Further records: PR5284,1402,4131,2989,2027. PR2027 reportedly disclaims complete original-problem coverage.

## Secondary candidate sweep

| JSP | Original mapping | Prior records / finding |
| --- | --- | --- |
| 000298 | Erdős360 | PR353 already offers constructive cubic-root coloring bound; PR926 and plby registrations5453/1678/3943 also exist. Complete optimal/asymptotic scope requires original-source review; a cubic-root upper bound alone is not automatically complete. |
| 000346 | Erdős421 | plby root explicitly states existence of one strictly increasing density-one sequence with all nonempty consecutive interval products distinct, and imports a large analytic dependency cone ending in CandidateDensity. PR457/470 are disclosed partial omission bounds. Source existence is a priority conflict even though this audit has not compiled the roughly100-module development. |
| 000643 | Erdős783 | plby root assembles unconditional prime-only lower bound, Tao reduction to primes, and terminal-prime construction into `AsymptoticResolution dickmanRho`. PR1687 registers it with four other problems. This is not the elementary finite reciprocal-product problem suggested by a quick paraphrase. |
| 000358 | Erdős439 | PR285 is a prior k-th-power-sums formalization; plby registrations5438/3961/1268 and PR923 exist. Requires full finite-coloring quantifiers, not a same-valued pair or one coloring. |

Fixed secondary source URLs:
- https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos421.lean
- https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos783.lean

## Limitations and next decision

No complete dependency-cone compiler or axiom audit was executed. Source inspection and previous submitters' logs are not an independently reproduced verdict. No prior proof has been established invalid by this audit. A candidate cannot be promoted as fresh merely because its registration PR was closed administratively or its catalog flag remains No.

If an eligible independent proof is eventually developed, preserve mathematical attribution and original public-history evidence. Recent organizer rejection comments also demand a dedicated owned proof repository; a branch inside an awards metadata fork was rejected. Research checkpoints in math-work remain useful, but final proof-home requirements need checking against the current official submission rules.

