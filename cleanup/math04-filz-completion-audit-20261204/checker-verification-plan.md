# Filz root checker verification plan

The local receipt establishes that root PR **140472** merged and that a workflow named **check-proof #140472** completed successfully. It also preserves the author's report of an accepted verdict and three axioms. The saved workflow object does not contain the job log, the checked file, the commit actually checked out, the checker version, or its axiom output. The following evidence would establish each remaining claim independently.

## Identities already fixed

| Item | Identifier |
|---|---|
| Repository and proof path | `lefttosolve2/open-math-agents`, `proofs/arxiv-1804.07104.lean` |
| PR head, base recorded at the PR, merge | `21f4ba98cf6a9723e803a89cd7e85dee58693c23`, `e496adbd5ed3c0d14c19592db930fe73b7ff31dc`, `3ca42d75aabcfd5f10cc83b1a664b30f1876dbfc` |
| Merged proof blob, SHA-256, size | `6a24fe84c34a1e433256e6156f8ed5db9e25ab0b`, `563bd5b208ba1e1a1049d408560148c0f90fe927d6e95e1b5e87584d6ec45b7d`, 420,808 bytes |
| PR date and author | Merged 2026-12-03 04:32:50 UTC, submitted by `tharunekam` |
| Workflow | Run `46364101529`, number `135758`, workflow ID `430825582` |
| Expected root symbol and claimed axioms | `_root_.OMA.solution`. PR text lists `propext`, `Classical.choice`, `Quot.sound`. |

## Direct source dependencies

| Input or symbol | Role in the checked proof |
|---|---|
| `OMAStatements.S_arxiv_1804_07104` | First direct import. Resolve its actual source file or checker-generated module and its own imports in the pinned package layout. The expected statement constant is `_root_.OMA.S_arxiv_1804_07104.main`. This identifier is used only as the explicit argument of `type_of%` at lines 22 and 10694. |
| `Mathlib` | Second and last direct import. Supplies the mathematical environment and tactic/elaborator dependencies. The exact Lean toolchain and resolved package revisions identify the meaning of `type_of%`, tactic options, default decidability instances, field notation, and imported lemmas. Locate their defining modules in that revision if the checker behavior is in doubt. |
| `OMA.R_arxiv_1804_07104_R1.H1`, `.H2`, `.main` | The first two are locally defined propositions, and the third is the local case-split theorem. None is imported as a proof. The latter targets the type of the root statement. |
| `Child1.child1_solution`, `Child2.child2_solution` | Explicit proof arguments at lines 10696–10697. H2 calls `Child2.PrimeCircle.allEven`; the reduction and children are inlined in the root blob. Separate upstream H1/H2 PR revisions are relevant to provenance, not modules required to build this file. |
| `Child2.PrimeCircle.CircleAt`, `finRotate`, `Nat.Prime` | `CircleAt` is local and explicitly expands to an equivalence on `Fin N` and a natural-number prime sum between the two `Fin.val + 1` labels. Verify that the pinned statement uses the same equivalence, ambient arithmetic, and cyclic successor. `rotationIndex` proves `(finRotate N k).val = (k.val+1) % N` for `N ≥ 2` (1982–1988). |
| `decide +kernel` and ordinary proof-producing tactics | Ninety-four explicit uses of `decide +kernel` cover the five finite families itemized in the companion audit. The final proof uses kernel-checked declarations if the checked build succeeded in the intended environment. Lexical matches by themselves establish no compilation result. Resource options here change recursion and heartbeat bounds. |

The local namespace and section stacks put line 10694 at outermost scope. The source has no custom local elaborator or syntax redefining the target. The kernel-level confirmation is to resolve the fully qualified names in the exact imported environment, inspect the elaborated types, and check the root's transitive dependencies. An accepted axiom list alone can miss use of an already-proved imported target with the same allowed axioms.

## Evidence to retrieve after access resumes

1. **Statement bytes.** Retrieve the repository's authoritative statement for `arxiv-1804.07104` at the merge and, if different, the tested checkout. Record the path, commit, blob ID, and bytes. Trace any checker transformation from that source to `OMAStatements.S_arxiv_1804_07104`; a module namespace is insufficient to infer the repository's physical path. Read the complete declaration for `OMA.S_arxiv_1804_07104.main`, including section variables or typeclass arguments. Identify how the statement is provided, such as a theorem placeholder. For comparison to the historical conjecture, retain the original problem text and its status as a separate source.
2. **Workflow and actual checkout.** The run object is available under repository Actions run `46364101529`. Capture `run_attempt`, event, head SHA, path, status, conclusion, timestamps, and linked PR data where emitted. The saved jobs and logs endpoints identify the next requests. Record the job ID, name, attempt, conclusion, individual step conclusions, and the exact checkout, download, or merge command that selected the proof input. An Actions event's SHA can identify a base or temporary merge. If the workflow dispatch selects the contributor's head separately, the executed checkout is decisive.
3. **Checker and inputs.** Retrieve the workflow file at the revision actually used, `tools/check.sh` as named by the submitter if the job used it, and the scripts, checker executable sources, policy, and wrappers actually invoked. Record their paths and revisions. Capture the project's `lean-toolchain`, Lake configuration, manifest or equivalent dependency lock, and any generated statement or proof module path. Determine how the checker resolves the canonical statement and tests `OMA.solution` against it. Check which source changes are permitted and which transitive axioms or target-declaration dependencies it rejects.
4. **Raw verdict.** Preserve the relevant job-step output or machine-readable checker artifact, with its line or record context. Look for the root problem ID, submitted path, compared declaration names or their mapping, substantive proof-check execution, exact verdict, exact axiom set, and errors or warnings. Record which fields the checker really emits. If an axiom list is omitted, report that field as unavailable. Establish that the checker ran for this proof and distinguish its verdict from the workflow exit status, including wrappers that might successfully post a rejection or skip a check.
5. **Applicability to the merge.** Compare the proof at the actual tested checkout with merged blob `6a24fe84c34a1e433256e6156f8ed5db9e25ab0b`. Compare statement bytes and the effective checker, environment and relevant dependency revisions as well. A successful PR-head check is direct evidence for that checkout. If merge-time inputs differ, identify the differences and preserve the scope of the original receipt.
6. **Independent kernel claim, if a pinned Lean environment becomes available.** Run the project’s verified checker on the exact proof and canonical statement. Preserve actual versions, input digests, commands, exit status, theorem name, type comparison and axiom output. The source scan and integer replay do not establish this result. A raw upstream receipt establishes what upstream checked without implying an independent rebuild.

## Exact target and proof-dependency tests

With the proof module loaded in the pinned Lean environment, this type-only comparison checks the quantifiers, one-based labels, adjacency operation and primality predicate against the public formulation. The first two examples require definitional equality of the propositions. These snippets have not been run in this workspace.

```lean
abbrev AuditExpectedFilz : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    ∃ a : Fin (2 * n) ≃ Fin (2 * n),
      ∀ k : Fin (2 * n),
        Nat.Prime ((a k).val + 1 + ((a (finRotate (2 * n) k)).val + 1))

example : (type_of% @_root_.OMA.S_arxiv_1804_07104.main) = AuditExpectedFilz := rfl
example : (type_of% @_root_.OMA.solution) = AuditExpectedFilz := rfl
#print axioms OMA.solution
#print axioms Child2.child2_solution
```

For proof independence, inspect the checker's actual dependency rule. When available, inspect fully elaborated proof dependencies for `OMA.solution` through the reduction and both children. Distinguish referring to the *type* of a statement during elaboration from using its *proof value*. Check for the imported target placeholder, `sorryAx`, any additional problem-specific axiom, and compiler trust axioms outside the pinned policy. Compare the root's reported axiom set with the author's three named axioms after normalizing order. Warnings arising solely from generation of a statement stub require checking whether the submitted proof depends on that stub's value.

The separate public confirmation of whether the formal statement represents the original problem requires the site's own review status and comparison with the historical text. It does not follow from any individual workflow step, merge, arithmetic transcript, or axiom report.

## Independent review of the two offline replays

I compared the programs' parsers and computations with the pinned Lean source. I verified the saved file hashes, summarized the detailed base-schedule evidence, and reconstructed the arithmetic worker's stdout bytes from its recorded results. I did not repeat the exhaustive arithmetic runs. Both programs reject proof inputs whose SHA-256 differs from the canonical source. Their reported output covers the numerical content of all five families of explicit `decide +kernel` obligations.

| Saved item | SHA-256 verified in this review |
|---|---|
| `arithmetic-replay.py` | `ccbb20e5d61d17b277b71ac8f9f63c51ceb58de594c0ad77d3ecda44c572e0ed` |
| `arithmetic-replay-receipt.json` | `069f25a1bce33c9c3fff76eaf1ebc61700b9e0d909fa377fe03028d55c0cbac4` |
| Arithmetic worker stdout | `149aff0602e76ade4c5e068164daf78cfb32ae6fa5b5493056e4aec73bef93f6` |
| `base-schedule-replay.py` | `21fcde417bf2086dfc71475198086d48511c3c05dd2b28775e2d4553878013ad` |
| `base-schedule-replay-evidence.json` | `a343c09e5a224508451d629a7d18a4074f620af572341b56720e3986ab028c33` |
| `base-schedule-replay-receipt.json` | `b67189ab9b769d0de51e314018494fcb32e91133c34a17835dac99bef137e34c` |

**Base schedule.** The script parses the actual ten choices and 28-by-10 literal table, verifies the complete census of permutations of up to three indices, and applies both guards from `ValidRow`. Its least-significant-first base-128 decoder matches `decode`, including the orientation bit. Its sorted list of component indices enforces the full permutation that `mask_sound` derives from the source's mask and length. The endpoint function reproduces the singleton and prescribed-boundary formulas in `ends`. Orientation agrees with `first` and `last`. The modulo-indexed loop tests the closing join, even for the one-token schedule; primality is deterministic trial division through the integer square root. Requiring that unused higher digits vanish strengthens the source decoder's condition for these data.

The detailed record contains 260 selected schedules and 20 skipped cells (14 fail the space condition, six are the excluded internal state). Its schedule lengths sum to 7,458, agreeing with the count of prime joins. It includes 28 ordinary circles at zero boundary paths, 27 of which have orders 4 through 56 in the root statement's domain. The order-two example serves the internal induction. For nonzero boundary size, the program checks joins between oriented components. Properties of their interiors still come from the Lean `Boundary` hypotheses and realization theorems.

**Primality and intervals.** The arithmetic script checks the source's declared block order, validates the full row syntax, accounts for 73 blocks of 64 plus one block of 50, and enforces strict backward factor references. Python modular exponentiation evaluates Lucas's criterion directly. The script checks every factor with multiplicity, the factor product, the 96-bit exponent bound, and identifies the base prime. The receipt records 4,721 full-power checks and 23,848 factor-exponent checks. Direct modular powers provide an implementation independent of Lean's fuel-bounded `residue`. The script's additional prime uniqueness condition is a strengthening on this input.

For the 288 finite groups, the five indices, gap equalities and feasibility inequalities match `Valid` and `Feasible`. Positivity of the recovered gaps ensures agreement with Lean's natural subtraction for every passing group. The previous inclusive upper bound determines the next inclusive lower bound. The twelve smaller explicit prime-tuple alternatives cover 57 through 39,999. The replay checks their actual references and endpoint inequalities. Their universal application via the source's interval-cover theorem and subsequent induction remains a mathematical dependency.

**Coefficients and shell credits.** The actual hexadecimal coefficient literal is decoded for all 900 positive indices. The sign split in the exact product test matches the two integer-to-natural exponent conversions. The returned integer height is 4,114,844 against the cap 4,120,000. The script obtains every finite floor sum from changes at multiples of the divisors, bypassing the 24-bit table, its division formula and its windowing code. It cross-checks 129 selected values against direct floor division. It then evaluates every cost for 1 through 125,000. Both neighboring indices, the zero-index offset, the clipping of signed excess, all twelve decimal bands, and natural division followed by one agree with the Lean definitions. It parses the checkpoint expectations from the source and compares them only after accumulating each group. All 25 reported values agree, ending at 12,368,280,909.

**Receipt coverage.** The arithmetic supervisor launches an isolated Python worker and records its exit status, output, input and script hashes, and stderr. The saved record reports Python 3.12.16, exit 0 and empty stderr. The saved JSON object contains checkpoint keys as strings; reconstructing the original worker serialization using numeric ordering reproduces its stdout digest. The base-schedule receipt is emitted by the program itself; its success, input, code and detailed evidence fields are internally consistent. Its process exit was observed separately by the operator. Hash agreement establishes consistency of the local files and outputs, without authenticating them as an upstream CI result.

The additional rational-margin check confirms a numerical consequence of the stated analytic bounds. For example, its factorial normalization uses the analytic estimate `log(2N) ≤ √N` in the specified range. The script hard-codes the mathematical formulas it evaluates, including some thresholds and coefficient scales. I compared those with the canonical source. The replay does not parse arbitrary Lean terms, execute Lean's table algorithm, or establish the analytic inequalities or unbounded induction by calculation. I found no discrepancy affecting either replay on the pinned input.
