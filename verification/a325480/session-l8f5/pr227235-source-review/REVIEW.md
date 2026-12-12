# Source review of existing A325480 H2 PR227235

**Result: no source-level blocker found to an unchanged, isolated current-stock replay. This is not a Lean acceptance receipt.**

This review is by session `sess-20261211-2248-l8f5`. The proof and existing submission belong to **adammcarter**. The reviewed pull request is [lefttosolve2/open-math-agents#227235](https://github.com/lefttosolve2/open-math-agents/pull/227235). No source edits, Lean execution, remote mutations, submission takeover, or duplicate PR were performed for this review. Its scope is exact source authentication, mathematical proof-chain inspection, and identifying concrete replay risks.

## Source and target

The original proof was retrieved from `adammcarter/open-math-agents`, commit `95ee8ce5dc032809b82a1ca01462551615ef1a80`, path `proofs/oeis-a325480.R1.H3.R2.H3.R1.H2.lean`.

| Item | Observed value |
| --- | --- |
| Git blob, recomputed from UTF-8 bytes | `e350c037ce7625606a1e9390ccf4ebed77fc4fdd` |
| SHA256 | `f1e5ebcb7e90913d520ebd775c5cfadc2a20799092d3515a4d828a02b92a4e65` |
| Size | 382,873 bytes; 379,550 characters; 2,492 lines |
| Direct import | `OMAReductions.R_oeis_a325480_R1_H3_R2_H3_R1` |
| Written final theorem | `OMA.solution : OMA.R_oeis_a325480_R1_H3_R2_H3_R1.H2` |
| Native replay verdict from this review | None |

The inspected current upstream `main` commit is `5d286366940bf15525d62d1506393ea5b9f06e7b`. Its H2 definition is exactly:

```lean
def H2 : Prop :=
  ∀ i < 35, 25 ≤ i → A325480Modular.checkOwnerSeed 36 i = true
```

The source ends with this exact named H2 type. The body introduces the index and the two range bounds, uses `interval_cases`, and applies the closed facts `A325480Modular.seed25` through `seed34`. Each seed fact has precisely the conclusion `checkOwnerSeed 36 i = true`, with no extra theorem parameters. There is no ambient `variable`, `parameter`, `include`, or `omit` declaration supplying hidden generalized hypotheses.

All four canonical files were retrieved at that same current commit. Their recomputed Git blobs and SHA256 values match the previous canonical pin `54ddab419029031c1de5c349ec2b936d735af00b`:

| Canonical module | Git blob |
| --- | --- |
| `OMAStatements.S_oeis_a325480` | `bd87d536a30ab2b4b87cc6dd861db80986a8301c` |
| `OMAReductions.R_oeis_a325480_R1` | `4cbf057059a6f2d5a3dbe92b688c61bfb37b3e8d` |
| `OMAReductions.R_oeis_a325480_R1_H3_R2` | `2bff8a28cb590e031ab430bd820a8417b4790112` |
| `OMAReductions.R_oeis_a325480_R1_H3_R2_H3_R1` | `4376db72da751ba00c011ce8fd40a835b8a4d086` |

`current-dependency-pins.json` contains the full repository/path/commit/module/byte/SHA256 mapping. In particular, the core reduction defining the private `checkOwnerSeed`, mask operations, and rank machinery is unchanged. This removes a specific source-identity concern about the proof's `open private ... from ...` bindings; actual elaboration still requires a native check with the correct generated module names.

## Proof method and soundness obligations

The proof uses a different certificate strategy from the separate Owner36 modular replay. It establishes its optimizations inside Lean and then discharges many smaller concrete Boolean propositions with `decide +kernel`.

1. **Canonical mask rejection (`A325480Modular.Cert`).** `deadAt` checks all allowable remaining cofactors against a selected pivot. `candidateMask_dead` and `stateMask_dead` connect that result to the original canonical masks. `Done` expresses that a state is already dead or its canonical sift yields no states. `expand_sound` requires exhaustive coverage of the original valid offsets before concluding that a whole sift branch is empty. These are soundness theorems about the original imported definitions, rather than replacements of the target.

2. **Guarded arithmetic acceleration (`A325480Modular.Fast`).** Shifted natural offsets, bounded valuation/logarithm computations, prime membership masks, and a checked modular inverse candidate make concrete reduction cheaper. The optimized branch is guarded by explicit bounds and prime checks; outside the guard it falls back to `Cert.deadAt`. The source proves `deadAt_fast`, `fdeadAt_eq`, `fvalid_eq`, `fkids_eq`, `fnode_eq`, and `fRange_eq`. Thus the faster implementation has a formal equivalence path to the original checker. This review did not find an unchecked compiler or evaluator assertion bridging that path.

3. **Free prime order (`A325480Modular.Free`).** The central `Cover N S U` property quantifies over every completion whose remaining prime list is a permutation of `U`, whose offsets lie in the original finite offset set, and whose combined state is pairwise valid. Every such completion must have a rejecting pivot. `cover_branch` permits choosing any remaining prime, with an explicit permutation proof. `cover_done` connects this invariant back to canonical sift completion, and `cover_seed` establishes the seed validity conditions from the ordinary index bound before yielding `checkOwnerSeed N i = true`. The choice of prime order therefore does not remove valid completions.

4. **Residue-class coverage (`A325480Modular.Cheap`).** `fclass_dead` and `fclass_cover` justify killing a family of children by a checked residue-class condition. `hcls_sound` establishes the coverage of every set bit in the accumulated child mask. `HC` covers valid children in a finite interval outside the mask; `CC` covers valid children inside it. `node_cover` combines `HC ... 0 (2*N-1)` and `CC` by cases on the mask bit, so every original valid offset is accounted for. Class-mask unions and casts carry explicit proofs. The final argument does not assume that a selected subset is dense enough or that omitted children can be ignored.

5. **Concrete seeds and assembly.** The source proves the width-36 remaining-prime list `r36`, constructs ten `Free.Cover` witnesses, and applies `Free.cover_seed` to each one. Explicit interval concatenations, checked class masks, and a few more deeply split child proofs compose those witnesses. The final theorem merely dispatches the ten indices in the existing H2 range.

### Concrete kernel decisions

There are 501 occurrences of `decide +kernel`, all in the ten concrete top-level seed blocks. The smaller helper equalities also use ordinary kernel proof-producing tactics such as `decide`, rewriting, and induction.

| Seed | `decide +kernel` calls | Local `have` statements in its top block |
| --- | ---: | ---: |
| 25 | 28 | 35 |
| 26 | 28 | 35 |
| 27 | 36 | 46 |
| 28 | 31 | 35 |
| 29 | 57 | 78 |
| 30 | 58 | 74 |
| 31 | 58 | 76 |
| 32 | 73 | 104 |
| 33 | 60 | 74 |
| 34 | 72 | 98 |

This decomposition and the formally justified pruning make an unchanged replay a useful candidate before investing further in the much larger alternate module chain. The PR author reports approximately nine minutes and 6.74 GB maximum resident memory on two local runs. That is **author-reported performance**, preserved in `github-pr-metadata.json`; it was not measured by this review and is not a promise about the current runtime.

## Admission and acceptance-bypass inventory

The source-only scanner masks nested comments and strings, then inventories the remaining text. It finds no `sorry`, `sorryAx`, `admit`, `axiom`, `unsafe`, `native_decide`, `implemented_by`, `extern`, `ofReduceBool`, `ofReduceNat`, `skipKernelTC`, `addDeclWithoutChecking`, `trustCompiler`, `unsafeCast`, or custom elaborator/initializer constructs in the proof source. It also finds no `#eval`, other hash commands, or `attribute` commands.

The only resource directives are ten occurrences of `set_option maxHeartbeats 0 in`, one per top seed proof. There is no source directive disabling kernel checking. The file contains no `<` immediately followed by an ASCII letter, so the specific `j<mid`/Matroid `<m` notation collision observed in the alternate Lookup file is absent here.

These are source findings. They do not establish the actual recursive axiom closure of imported declarations or prove that every tactic elaborates under the current toolchain. A fresh native audit of `OMA.solution` must still permit only the intended standard axioms, conventionally `propext`, `Classical.choice`, and `Quot.sound`. It should reject `sorryAx` or any unapproved inherited axiom even though no new axiom declaration occurs in this file.

## Focused replay recommendations

Replay the exact original source in an isolated import closure containing the four current canonical modules. Do not combine it with the separate `Owner36LookupBlocks` proof environment: both define names such as `A325480Modular.Cert.offsets`, `valid`, `chkKids`, and `seedSt`. Those are genuine namespace collisions if both modules are imported, although unused object files merely being present in a search path do not create the collision.

No source change is indicated by this review. Use the genuine current stock compiler/checker configuration, retain the original bytes, and collect the actual compiler command and full result. Then independently kernel-check the proof object, bind `OMA.solution` to the unchanged canonical H2 type, and record its recursive axiom report. A small separate audit module may also bind each of the ten seed theorems to its exact original conclusion. Preserve source/runtime/object hashes and raw success or failure output.

The review does not establish current checker acceptance, a merge decision, or a solution of the full A325480 root problem. This PR addresses the registered H2 seed range only. Existing PR ownership and author credit should remain unchanged; a successful replay belongs in verification evidence for that existing submission.

## Reproduction and retained files

From this directory, run `python3 static_review.py`. It authenticates the saved original source and all four dependency files, reproduces the lexical counts and seed-block inventory, and writes `source-audit.json` plus `declarations.json`. It never imports or executes Lean code and never substitutes a simulated compiler verdict.

The original proof bytes, pinned canonical sources, `source-pins.json`, `current-target-pins.json`, `current-dependency-pins.json`, and observed PR metadata are retained alongside this report. `source-audit.json` explicitly records `native_replay_verdict: null`, with native compiler, kernel, recursive-axiom, H2, and root acceptance claims all unset or false.
