# Candidate optimization: prove a cached original trace, then replay it

Session: `sess-20261210-0026-92ea`.

**Status: source-reviewed, unimplemented, and unverified.** This document records one candidate optimization of the unchanged original Boolean predicate. It establishes no finite case, registered hypothesis, canonical acceptance, or measured memory improvement. It does not modify the separately owned selector/trie checker.

## Proposal

Separate original trace reconstruction and original trace replay into independently checked theorem declarations. Prove that the original reconstructed trace equals a closed literal trace, then rewrite by that equality before checking the original replay.

This preserves `complete`, `e107DispatchCase`, the original array database, and the original resolver. The possible benefit is a kernel declaration boundary between reconstruction reduction and replay reduction, not a trusted replacement algorithm.

## Exact source basis

The frozen original is:

- Repository: `tharunekam/math-work`.
- Commit: `5f7caee863704c244145fe84a90e180e76212c8d`.
- Git blob: `e846137a754b69cb4dfec5e82ffae9845a6d5c78`.
- Path: `verification/e107-reduced-9538/one-split/sess-20261209-0333-bdd2/registered/proofs/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H2.lean`.
- Size: 413,309 bytes.
- SHA256: `26ecbd332c473bb4bc3ac52147a44ca009ea9d33ae599e022a9a804675afb3cb`.

[Read the frozen original](https://github.com/tharunekam/math-work/blob/5f7caee863704c244145fe84a90e180e76212c8d/verification/e107-reduced-9538/one-split/sess-20261209-0333-bdd2/registered/proofs/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H2.lean).

The checked-in packet builder and singleton diagnostic were inspected at `6b3da4d4a3688f5643958807640ef95406900227`. The authenticated projection is `verification/e107-reduced-9538/session-92ea/native/projection-v2.tar.gz`, 453,447 bytes, SHA256 `388364cd52fbc436fc59585ac662a1d40cd5d01b8bcf63c51024713d86221b7a`.

The current Init-only core is 244,183 bytes, SHA256 `ce625e61d87e9a9a12a8d2ec72b9b25a42de23d3872f47bba23492b67ac1ea16`. Its source-binding manifest is 20,814 bytes, SHA256 `01821adfc7b75496cf25e0967f1034ba12898284125ee39cb8bc8aedf6743f44`.

The independent in-memory archive review confirmed that all four computational declaration blocks below occur byte-for-byte in both the original and current core. The governing copied spans have no substitutions:

| Original span | Relevant declarations | SHA256 of copied span |
| --- | --- | --- |
| 2742–2944 | `run`, `reconstructed` and their computational closure | `7e5f9966398ae904926616a8287ec8aa3288e0126017e5a01d65b5d85855152e` |
| 3381–3456 | `hybridTrace`, `traceChecks` and their data | `82e4ebc683886bf77ba3b5982888b1fb32cb8b5202f8a84b1869f94164e157b1` |

Individual declaration hashes include one terminal LF:

| Declaration | Original location | Current core start | SHA256 |
| --- | --- | --- | --- |
| `traceChecks` | 3455–3456 | 1504 | `d602a560e3553c73963f53c0b539d6f0e752f8150418bc40668f9ff78b462c63` |
| `hybridTrace` | 3441–3444 | 1490 | `5fd76a7b4049a8bc34e1d945ee2568bc847f618c599af5e9c6905e633dffb988` |
| `reconstructed` | 2934–2935 | 1380 | `05b4f8d28c661604856875d33a701066bd8a0201d30816c48578bf60a0458b10` |
| `run` | 2896–2925 | 1342 | `f4468892b9f896d68ea636ecce1af9209ef34ad32d253fbb45ce3895ce540d9b` |

The relevant definitions are unchanged:

```lean
private def traceChecks (db : Array Clause) (steps : List Step) : Bool :=
  decide (readClause (replay db steps) (db.size + steps.length - 1) = empty)

private def hybridTrace (i : Fin 990) : List Step :=
  match compactParents i.val with
  | [] => reconstructed selectedRaw (unitsAt i.val)
      (OMA.E107ReachChoices.branchLiterals i.val)
  | j :: js => [⟨j, js, empty⟩]

def reconstructed (raw : Array (Array Nat)) (units choices : List Nat) : List Step :=
  run (withUnits (start 1925 raw) units) choices
```

Here `traceChecks` and `hybridTrace` are private declarations in `OMA.E107CompactProof`. The original `reconstructed` and private `run` are in `OMA.E107TraceSolver`. The canonical four-range reducer additionally gives support declarations private visibility; a candidate proof must resolve the exact imported private types and definitions, rather than recreate nominally similar types.

The exact frozen obligation remains:

```lean
private def complete (i : Fin 990) : Prop :=
  splitChecks (caseDB selectedBase (unitsAt i.val)) (fun _ => hybridTrace i)
    (splitHints i.val) = true

private def e107DispatchCase (n : Nat) : Prop :=
  complete ⟨n % 990, Nat.mod_lt _ (by decide)⟩
```

## Concrete proof obligations

Use fallback case 10 as the first experiment. Its source-bound branch-choice count is seven; the original reconstruction loop is bounded by `choices.length + 4096`, hence 4103 for this input. This is a syntactic loop bound, not an observed iteration count, trace size, runtime, or memory measurement. Case 10 has no compact trace and no split hint. Case zero instead uses a compact one-step trace and does not test the reconstruction path.

Let `i10 : Fin 990` have value 10, and let `db10` abbreviate the unchanged `caseDB selectedBase (unitsAt 10)`. Materialize a closed literal `T10 : List Step` using the exact original imported `Step` and `Clause` types.

The required theorems are:

1. **Exact reconstruction equality**
   ```lean
   h10 : hybridTrace i10 = T10
   ```
   This must be checked against the unchanged original reconstruction. A definitional-equality proof is the first candidate; it has not been implemented or checked.

2. **Original replay acceptance**
   ```lean
   k10 : traceChecks db10 T10 = true
   ```
   The original `replay`, `readClause`, array operations, `Clause.resolve`, and `pivotIndex` remain unchanged.

3. **Transport to the original Boolean**
   ```lean
   (congrArg (traceChecks db10) h10).trans k10
   ```
   This establishes `traceChecks db10 (hybridTrace i10) = true`. Unfolding the existing case-10 fallback branch then gives the unchanged `complete` and `e107DispatchCase` obligation.

These are proposed proof obligations, not declarations that have passed Lean. Compiled execution may produce candidate literal data, but only the checked equality establishes that those data are the original trace. No compiler result, external serializer, or generated hash substitutes for that equality.

The original `Step` structure does not declare a `DecidableEq` instance. Consequently, `decide +kernel` for the trace equality is not immediately available without further justified setup. A definitionally equal closed literal can instead be proposed for an equality proof such as reflexivity, with the full original computation still checked. No such proof is claimed here.

## Kernel basis for the possible memory benefit

All kernel references below are pinned to Lean commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, the release used by the diagnostic.

1. [`src/kernel/type_checker.cpp`](https://github.com/leanprover/lean4/blob/819816b2e0a3bf405af45ae5c7af2491d8f5bee6/src/kernel/type_checker.cpp), Git blob `0fae62c2c1a52390cabaa047a3671c77f713bd50`: `whnf` consults and populates an expression-indexed reduction cache. An owning `type_checker` allocates a state; its destructor deletes that state.
2. [`src/kernel/type_checker.h`](https://github.com/leanprover/lean4/blob/819816b2e0a3bf405af45ae5c7af2491d8f5bee6/src/kernel/type_checker.h), Git blob `0625c7cddc20df3667129c28fffd11bd76c35497`: the checker state contains the weak-head reduction, unfolding, inference, and definitional-equality caches.
3. [`src/kernel/environment.cpp`](https://github.com/leanprover/lean4/blob/819816b2e0a3bf405af45ae5c7af2491d8f5bee6/src/kernel/environment.cpp), Git blob `8e302240ad0a6394bad8e1b4125f63aff4b54a53`: `environment::add_theorem` creates a local `type_checker`, checks the declaration, and then leaves that scope.
4. [`src/Lean/Elab/Tactic/Decide.lean`](https://github.com/leanprover/lean4/blob/819816b2e0a3bf405af45ae5c7af2491d8f5bee6/src/Lean/Elab/Tactic/Decide.lean), Git blob `929dd0a01dc12e7df21860ef791f6a2cf2a038c0`: `decide +kernel` checks via `mkAuxLemma`, with a per-module type-indexed cache, rather than treating compiled evaluation as proof.

**The two textual uses of `steps` in `traceChecks` do not establish that reconstruction actually executes twice.** Kernel memoization can reuse reductions. Merely adding a source-level `let steps := ...` is therefore not an established optimization.

The proposed benefit is instead a checked theorem boundary. Once `h10` has been checked, the replay theorem can use its opaque proof constant and the literal trace. It need not normalize reconstruction merely to apply that equality. This could separate reconstruction-related and replay-related kernel cache lifetimes.

This is a source-based rationale, not a measured RSS guarantee. Elaborator state, persistent expressions, allocation behavior, the literal trace itself, and unchanged database evaluation can still contribute substantial memory.

## Feasibility limits and canonical integration

The equality phase must still fit the entire original reconstruction. If reconstruction alone exceeds the memory allowance, this experiment fails before replay. The proposal also leaves all original selected-array read costs intact.

Splitting the reconstruction loop itself would require an exact state-transition decomposition preserving watches, trail, restart state, learned steps, and early returns. No existing such equality was identified, and this document does not propose or claim a new decomposition proof.

The pinned canonical [`tools/lint.py`](https://github.com/lefttosolve2/open-math-agents/blob/c6e778012e2186c25834ce22e746123c19c5e7f2/tools/lint.py), blob `1de1860775096b64aa201a05483e73a5b8309d61` at upstream commit `c6e778012e2186c25834ce22e746123c19c5e7f2`, requires the registered parent import and permits only subsequent Mathlib imports. An arbitrary external cache module cannot be added to a canonical leaf. Private cache definitions and equality lemmas would need to be included in the permitted proof source.

The normal proof-source cap is 512 KiB; the linter supports explicitly listed exceptions, but no exception is assumed for this proposal. Trace literals and their proofs must be measured against the applicable cap. Local diagnostic modules do not themselves supply canonical publication eligibility.

## Proposed test and acceptance boundary

A minimal experiment would check one exact case-10 trace equality followed by one original replay theorem, preserving separate strict compiler, exact named-axiom, independent-kernel, timing, and peak-RSS records. Both phases must bind source, object, dependency, and runtime identities. A successful source-bound Init-only diagnostic would still require a fresh canonical check for the registered proof.

No implementation, Lean execution, new proof, successful memory reduction, branch mutation, or claim was performed by this read-only analysis. The only proposed computation is the original one, separated by a fully proved equality.
