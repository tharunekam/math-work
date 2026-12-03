# Kernel review of OEIS-A242879 R1 H1

The finite goal covers every natural number from 4 through 3000, inclusive. The original proof and data come from joaonevess, upstream PR #148823. The proposed edits change how Lean checks that certificate. The final theorem in the complete candidate has the identical source text as the original.

## Evidence from the original check

The unchanged official invocation rejected SHA-256 `02f40cccea7b3a9c4ba90966267c9e48437c5882356ae8c77550e65ca11901b7`. The candidate compiler returned 137 with an empty diagnostic, before its 1,800-second timeout. Total checker time was 923 seconds, including module staging and prerequisite compilation. The first 30-second progress sample observing the candidate was at 570 seconds. The largest waited-child RSS over the whole run was 4,218,544 KiB. This is consistent with a SIGKILL; shell status alone does not identify its sender or memory pressure as the cause. No per-declaration or concurrent-proof measurements survived.

## Kernel and proof scheduling

Lean 4.33.1's command-line frontend generally enables asynchronous elaboration. This is visible in `Lean/Elab/Frontend.lean:292`. The single-declaration branch in `Lean/Elab/MutualDef.lean:1237` checks whether the source declaration is a theorem, and sends a proof-valued ordinary definition down its synchronous elaboration path. In `Lean/Elab/Tactic/Decide.lean:105–118`, `decide +kernel` checks the expensive proof in a local auxiliary theorem synchronously. The enclosing declaration is then cheap. Other declarations and other kernel work can still be asynchronous.

Consequently changing just the 40 heavy top-level theorem commands to proof-valued definitions could suffice if the fatal high-water mark was caused by overlapping calculations. That change does not reduce the size or work of a 150-item decision in isolation. Ten 15-item leaves per group also cap the work and lifetime of each decision's term and reduction caches. Actual peak and runtime require measurements.

## Bounded decisions and operand evaluation

* The kernel semantics of the bounded universal are in `Init/Data/Nat/Lemmas.lean:1769–1792`. It builds successively restricted predicate functions and recurses non-tail through the bound. The file's tail-recursive compiler substitution is runtime-only. A success result traverses all inputs. For `fun i _ => ...` the actual arithmetic does not depend on proof arguments. The similarity of numeric truth values alone does not establish a kernel slowdown factor.
* The same file defines `Nat.allLTTR` at line 1798 and proves its exact equivalence at line 1827. Applying `Nat.allLTTR_eq_true.mp` before deciding a closed Boolean equality exposes that Bool loop to ordinary kernel reduction. The implementation visits ascending indices with a decreasing structurally recursive counter and uses subtraction to produce each numeric index. The original theorem type is preserved.
* `List.getD` expands to option lookup in `Init/Data/List/BasicAux.lean:43`. The List instance in `Init/GetElem.lean:322–339` recursively removes one cons per predecessor and performs no up-front length check. `primeAt` selects a chunk with division by 150, then selects within it by the remainder. Late inputs can traverse 19 outer and as many as 149 inner tails for one evaluated lookup. `entryAt` uses the same layout for triples. Repeated textual appearances of a lookup are an upper bound on duplication, not proof of independent cost. Reduction caches can share work.
* `Bool.and` and `Bool.or` match their first argument (`Init/Prelude.lean:1199–1217`). `List.all`, `List.any`, and `List.range'` have their respective structural equations in `Init/Data/List/Basic.lean:1906,1926,2125`. A prime always walks all 166 divisor guards. Remainder arithmetic occurs only while the guard `p < d*d` is false. Composite search stops at its first proper divisor. `range'` emits a growing start expression. A source-level let around an endpoint does not establish strict sharing under kernel beta and zeta reduction.
* An alternate forcing pilot matches a natural number before reconstructing the zero/successor argument for its continuation. The case elimination forces a lazy table lookup before passing the endpoint to the 166-guard predicate. Its generic equality follows by `cases x <;> rfl`. The pilot also supplies three symbolic equations recovering the original Boolean expressions via this equality. An actual speedup is unverified.
* Both endpoint primality checks were retained in the frozen candidate. A separate minimal simplification would remove `pB (primeAt k)` from `okIdx`: the induction hypothesis in `count_all` already supplies that prime, while the Boolean proof currently calls the corresponding hypothesis h1 and never uses it. This saves 3,000 primality calls. It is independent of the factorial strategy.

## Source-level work on this exact certificate

| Work | All transition checks | All witness-row checks | Matched 15 transitions | Matched 15 witness rows |
| --- | ---: | ---: | ---: | ---: |
| Rows | 3,000 | 2,997 | 15 | 15 |
| Prime trial-divisor guards | 996,000 | 995,004 | 4,980 | 4,980 |
| Prime trial remainders | 625,578 | 195,259 | 4,653 | 2,153 |
| Gap composite values | 24,455 | — | 183 | — |
| Gap trial remainders | 151,847 | — | 1,857 | — |

The original witness rows perform 5,994 primality tests using just 328 distinct primes. The table omits each witness's required congruence modulo operation, of which there are two per row. These counts describe source-level arithmetic for direct evaluation, before caching or recomputation. They are not timings. The matched leaves start at 2715 and 2929, respectively.

## Interval-gcd fallback

For `2 ≤ p`, `b < p`, and `p < (b+1)^2`, coprimality to `b!` is equivalent to primality. If `p` were composite, `Nat.minFac_sq_le_self` gives `minFac(p)^2 ≤ p`. On the other hand `Nat.coprime_factorial_iff` yields `b < minFac(p)`; monotonicity of squaring contradicts the upper bound. In the other direction, a prime larger than b is coprime to `b!` by `Nat.Prime.coprime_factorial_of_lt`. These pinned lemmas are in mathlib's `Data/Nat/Prime/Defs.lean:368` and `Data/Nat/Prime/Factorial.lean:30–42`. Natural-number coprimality unfolds to gcd equal to one in `Init/Data/Nat/Coprime.lean:25`.

| Input | Exact test |
| --- | --- |
| 0 through 3 | Ordinary decision for primality |
| 4 through 15 | gcd(p, 3!) = 1 |
| 16 through 168 | gcd(p, 12!) = 1 |
| 169 through 27,555 | gcd(p, 165!) = 1 |

All factorial operands used during mass checking are literal naturals, with a single `decide +kernel` equality establishing the 165! literal. In the shipped `libleancpp.a`, the disassembled `type_checker.cpp.o` has a direct relocation from `lean::type_checker::reduce_nat` to `lean::nat_gcd`. This is the pinned kernel's natural-literal reducer. The definition's executable-code extern annotation is unnecessary for this proof. The prime checker and its complement each carry the less-than-27,556 guard. This deliberately rejects both statuses beyond the certified range. No entry or gap in these original tables reaches the cutoff. Within the range the complement classifies 0 and 1 as nonprime as well, which is consistent with the lemma required by the consumer.

Independent Python computations verified the exact factorial literal, agreement with an ordinary sieve at every value from 0 to 27,555, all 3,001 consecutive primes up to 27,457, and all 2,997 witness triples. The arithmetic details are in `arithmetic-audit.json`. A second agent also reviewed the generic lemma, bounds and complement on paper. Kernel elaboration remains a separate check.

## Diagnostics, full candidate and validation

1. Compare the original 15-point bounded-universal decision with the Boolean-loop formulation using the same two concrete ranges and identical indexing. Keep these heavy declarations proof-valued definitions. Time individual declarations when possible. Because the auxiliary lemma cache is keyed by type, use distinct underlying certificates when comparing proof bodies.
2. If bounded recursion is not the main cost, `strict-pilot15.lean` isolates strict operand evaluation while retaining both original endpoint checks and original prime/composite arithmetics. `factorial-pilot15.lean` isolates the arithmetic change while retaining the original tables, lookups and endpoint checks. Both use the same Boolean-loop outer control and have typed guards. Neither is an official proof submission.
3. The ready full fallback is `factorial-v1/proofs/oeis-a242879.R1.H1.lean`, SHA-256 `f62f9301506278b4d89dd759c5c81844ceb1bf66c83d4d465e7e33f20e7475c4`, 162,342 bytes. `factorial-v1/generate.py` consumes frozen split-15 source `b8b9f5f6…` and `factorial-checker.lean`. Reversing its 400 leaf-proof replacements recovers every byte after `lemma gap_sound` in the split-15 baseline, including all 40 joins. `manifest.json` records the generator and component hashes. Rebuilding twice gave identical files. The unchanged stock static linter passed and recognized `OMA.solution : OMA.R_oeis_a242879_R1.H1`.
4. Successful pilot elaboration, complete-file elaboration, exact target checking, axiom auditing, and the unmodified official checker are distinct stages. Full-file runtime extrapolation from one expensive leaf in each family is tentative. Record the source hash for any accepted official run. No Lean process or remote write was performed by this analysis.
