# A325480 seed25 offset2 diagnostic

Session: sess-20261211-2248-l8f5. This directory owns diagnostic sources only. No original source, certificate bit word, theorem interface, or source archive is modified. No local Lean runtime is available; these sources have not compiled yet.

## Observed failure

Run 48901493495, attempt1, compiled and independently replayed the repaired Owner36LookupBlocks. The original G00 Result failed at offset2, after48.457seconds, with a generic stuck Decidable message. Its other three offset proofs produced no compiler diagnostic. This is not evidence that offset2 evaluates false. The failed assembly reports sorryAx because Lean recovered from that compiler error; it is not accepted.

Pinned Lean source at819816b2e0a3bf405af45ae5c7af2491d8f5bee6 shows that Decide.doKernel catches mkAuxLemma exceptions. If the fallback elaborator reduction stays stuck, the printed generic diagnostic replaces the original kernel exception.

## First run: uncaught stock kernel construction

Owner36Offset2KernelDiagnosticL8f5.lean uses the original G00 packedOracle/allAuthentic instance and the exact 933-bit offset2 code. It calls the stock public mkDecideProof and mkAuxLemma APIs, disables the auxiliary-lemma cache, and preserves synchronous Elab.async=false. It omits only Decide's exception replacement. Limits remain maxRecDepth1000000 and maxHeartbeats0. It introduces no axiom, trust override, native_decide, or changed mathematical premise.

Use the authenticated third-run dependency build, with all14 previously successful module objects and sidecars, and the same freshly authenticated Lean4.33.1/Mathlib/FC runtime. The old failed-second-run13-module partial authenticator must not be relabelled or reused as evidence for this14-module set. Preserve original receipts, immutable source identities, imports and all sidecars. Existing proof/run acceptance remains false until its own full gate passes.

Place the diagnostic file at the root of the prepared build. Retain the genuine runtime LEAN_PATH with this build first and run from that build directory:

```sh
lean --root=. -j1 -M12000 -DElab.async=false -DwarningAsError=true -o Owner36Offset2KernelDiagnosticL8f5.olean Owner36Offset2KernelDiagnosticL8f5.lean
```

Capture exact argv, runtime/source/import hashes, both streams, elapsed time and exit code. If and only if compilation succeeds, independently replay:

```sh
leanchecker -v Owner36Offset2KernelDiagnosticL8f5
```

A successful helper diagnostic still does not accept the unchanged original G00Result file, seed25 assembly, or original registered H2.

## Optional separate computation

Owner36Offset2EvalDiagnosticL8f5.lean evaluates the same checkBlock expression using #eval. Its printed Boolean is diagnostic evidence only. It creates no proof or native_decide axiom. Run it separately because imported native/IR code availability may differ from logical reduction:

```sh
lean --root=. -j1 -M12000 -DElab.async=false -DwarningAsError=true Owner36Offset2EvalDiagnosticL8f5.lean
```

Read outcomes literally: a resource exception from the first source identifies a kernel resource limit; a structural/type exception identifies a reduction obstruction requiring inspection; a false printed Boolean from the optional computation suggests certificate or implementation mismatch but is not a kernel refutation. A true printed Boolean does not establish a theorem.

## Public API evidence

All paths are from leanprover/lean4 at819816b2e0a3bf405af45ae5c7af2491d8f5bee6:

- src/Lean/Elab/Tactic/Decide.lean, blob929dd0a01dc12e7df21860ef791f6a2cf2a038c0: stock kernel proof construction and exception masking.
- src/Lean/Meta/AppBuilder.lean, blobc6230e3956942cea7534794f697db8f6fc4d0a91: public mkDecideProof.
- src/Lean/Meta/Tactic/AuxLemma.lean, blobfc8a5bf2eb0b47579eb98ce755152d5fc70cc810: public mkAuxLemma, with normal addDecl checking.

Original certificate mathematics and source remain credited to their authors. This session owns only the explicit notation repair, replay and diagnostic work.

## Observed first diagnostic and bounded resource retry

Run48904150511 at03deb67082c22d1ab1963a0fc7219e6970845b48 authenticated the14-module prefix and then exposed the genuine kernel exception: `(kernel) excessive memory consumption detected`, compiler exit1 after41.465s with-M12000. It was neither a recursion message nor a timeout. The separate evaluation returned true after7.078s; it remains computation-only. No theorem, original Result or seed was accepted.

The next diagnostic changes only the compiler memory allowance to-M24000, reserves16GiB additional swap on the disposable runner, and records /usr/bin/time resource measurements for each command. Original Lean source, checkBlock word, dependencies, source/type/axiom/kernel gates are unchanged. Commands still have a1800second wall-clock deadline, enforced by timeout with a30second kill grace. The genuine independent kernel replay is still required on a successful compiler result. Larger memory is a resource experiment, not a claim that the original full seed passes. The earlier-M12000 commands above document the first diagnostic.
