# Erdős 1052, exponent-seven residual bound

The registered target is the assertion that the 2-adic valuation is bounded under the hypotheses in H2. These checkpoints do not establish the original finiteness conjecture. The research follows W43 at 95984cf19e2e7654163d313ff5c97a2a0fbfc29e. Its finite path checker adapts @nocluetoday's PR 52334 and the earlier reductions credited in the source. The next-prime split is due to @alanaut24.

| Case | Exhausted numerical tree | Check performed |
| --- | ---: | --- |
| High | 889,140 states | W43 search, with ten boundary overrides in the shorter reconstruction |
| Anchor 5 | 25,525 | Every cutoff and ordered child replayed independently, depth 36 |
| Anchor 17 | 74,797 | Complete Strong trace, depth 40. A second 52,230-state search and an independent divisor-based replay also closed |
| Anchor 257 | 105,041 | Every inequality and ordered child replayed independently, depth 40. The 28,463-byte rank tape reconstructs every node |

The files under assembly and leaf13/candidate contain single-file candidates for the registered parent and next-prime-13 leaf. Upstream lint accepts both files. MathFleet.W99.scale_balance and ExponentSeven.FixedFive.initial_partition have separate Lean 4.33.1 receipts. The initial partition leaves five explicit states. Neither helper settles a registered target. The W43 source data for 97 chunks of the 402-node leaf was checked against each archived source and receipt hash.

The official checker, tools/check.sh, is from lefttosolve2/open-math-agents commit dd6ddf0a43d7f68e563e0c11941fe4f291a36b96. Its catalog pins formal-conjectures 9097e2f90e66d2f6244209cb1c07f7120d17ec53 and Lean 4.33.1. The two candidates are on the worker branch in commits 26c4e6c3f4f3a94ef669eea0d1f1cf86bc8f1bb3 and 4c06b2e158c3d911c9a9cd281fef84427c889c2e. Both source blob hashes were re-fetched and matched. The GitHub verification jobs are at https://github.com/tharunekam/math-work/actions/runs/47487898413. Neither candidate had an accepted official verdict at this checkpoint.

The sibling ending in H3.R2.H1 has an earlier exact filing, https://github.com/lefttosolve2/open-math-agents/pull/193928. W99 made no submission for that path. The exact registered H2 and the next-prime-13 H3 require fresh filing checks immediately before any submission.

The second hosted check of the next-prime-13 proof produced precisely two elaboration errors at the two uses of primality of 547. The third revision shares one explicit proof of primality and supplies a witness for divisibility of 2188. See leaf13/second-hosted-errors.json and the corresponding verdict. The new prime-47 candidate uses a 53,032-state finite search and is under independent official verification in run 47490336711. The fixed-257 branch includes a separately kernel-checked gcd exclusion rule, five terminal states, and a four-node subtree.

The recovered W72 finite Sidon repair pair has two clean accepted receipts. The submission fork exposes its verified tree at commit 2dcc89fee7a91ac6a6c7184d1eec79349285d097. The upstream create endpoint returned HTTP 403 and GitHub's local Brave comparison view returned HTTP 500 on refresh. The complete CLI submission record is in cleanup/w72/publisher-recovery.json.

Two hosted parent workers received a shutdown signal during the official checker and returned 143 without a verdict. Their dated messages are in assembly/termination-47488318403.json and assembly/termination-47489627806.json. The revised parent delegates High to 122 named pieces, with at most 9,979 nodes per piece of the original frozen tree. Each internal boundary is a further theorem obligation. The assembled 366,813-byte file passed upstream lint.

Standalone least-prime 47 has earlier exact submissions #186659 and #189525. The zero pending-path responses from the site had missed both open PRs. W99 retired the case from publication. The 43-present, 47-present sister has a different statement and a separate certificate.

The official Lean 4.33.1 checker accepted the exact next-prime-13 H3 in run 47490881732. The exit code is zero. The complete receipt, source hash, toolchain pins, stdout and audit log are in leaf13/verification/47490881732. The proof restores the three stripped primes, constructs the normalized starting state, and formally closes its 402-node branch. The original Erdős 1052 conjecture and the enclosing exponent-seven bound remain open. Independent verification of the dedicated one-file branch on ae568002 is in run 47491486497. The proof credits its antecedents and the existing W43 certificate.

A kernel-checked conditional composition lemma establishes that the 122 High contradictions suffice for the parent. The reachable-state audit found 880,494 actual High states and all 121 cut edges. The separate arithmetic contradictions in High remain to be formally checked.

W99 withheld the accepted next-prime-13 proof after a stronger mathematical comparison. The exact H3 filename had no earlier filing, yet the accepted arithmetic in #40581 supplies the residual weights and balance. The result in #52617 forces either 11 or 17, and the H3 cutoff excludes 11. The 17-present exclusion in #57487 then supplies the contradiction. The earlier argument therefore covers H3 even without its 13-present condition. The new independently checked certificate stays in the research archive; no W99 submission or leaderboard credit is claimed for H3.

The clean next-prime-13 replay also passed on the one-file branch 2f9e858849ab3f24fdbc1339ae13e93cb3ee6407, complete run 47491486497. See leaf13/submission/existing-implication.md for the decision to withhold, the exact prior proof citations and the algebraic mapping. The first 43-present/47-present candidate in run 47491089834 was rejected. Its error expressions expose 23 invalid witness-or-hit cells; the numeric packing validator and Lean decoder must agree on every word.

The first-gcd stopping rule in the 43+47 generator now agrees with the Lean decoder. The corrected H1 packed source reproduces 132,995 cells and 92,272 composite jumps. The separate corrected H4 reproduces 83,120 cells and 51,761 jumps. Each has a clean one-file candidate branch against fa859800816d3f5a8265d736c5c347aeea86adab. These are research candidates pending kernel acceptance.

The partitioned parent run 47491817362 ended after the hosted runner received a shutdown signal. No official parent verdict was issued. Its root arithmetic comparisons, conditional assembly, and corrected boundary coverage are available as separate verified research results.

## The four 43-present cases

The official checker accepted the registered 37-, 43-, 47-present H1 with exit zero. Its normalized reserve list is [3, 13, 31, 37, 43, 47], its floor is 48, and its exponent is 28. The 176 proof groups eliminate 65,214 states. Run 47492976261 contains the original receipt. Run 47495391227 rechecks the single-file commit `2b29d9fdd8a6530b5a853eb222ef85caa91d238f` at upstream base `d78bcb588ac3eb4057842895bf2e347c967c414e`. The exact target, checker logs and original attribution are in six47after43. A commit with the same tree exists in the submission fork. Release follows a clean replay and comparison with earlier proofs.

@mkahugu supplied the four-child reduction in #190565. @kunyoungparkk supplied the BudgetWalk verifier. The 61-present and 103-present alternatives use separate 59,916- and 83,835-state exhaustions. The remaining alternative forces one of 71, 191, 257 or 383. Its first official run exposed errors in the price proof, primality elaboration and a certificate row. In the corrected exhaustion, repeated reserves close by distinctness. Run 47496638836 checks all three revised source files. The submission record treats each child's result separately.

For the next-prime-11 branch, the exact H2 candidate passes upstream lint. Its 37 and 43 residuals cover 546,683 and 293,164 reachable states respectively in W43's existing trace. The complete source and component map are in next11/residual. The compact prefix and the analytic bridge have separate checks. The earlier seventeen-present bound and W43's existing tree are credited in the sources. Formal acceptance of the 839,847-state candidate is outstanding.
