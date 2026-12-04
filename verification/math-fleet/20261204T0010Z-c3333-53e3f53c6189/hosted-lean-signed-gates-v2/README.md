# Signed gate assembly — hosted request V2

This isolated request retains **5 modules / 54 reports**: Geometry35 (23), Sinz35
(7), Encoding35 (7), CounterGates35Review (6), and SignedGateAssembly35Review (11).
The first four exact sources compiled in signed V1 and contributed 43 allowed
reports to its successful partial audit. The repaired eleven-report source is
uncompiled. All five sources and all 54 reports must pass again for acceptance.

## Actual failure and exact repair

Signed V1 run 47265903145, job 144816319913, head
8f7fbbdefa7b5d1cae2e74b06d4c4b1324b174ef produced a false whole-request receipt.
The exact raw receipt is 20,622 bytes, SHA-256
6e6faefa2cecef689fae2c4e992142c8d33c0a27ca5d927474f7f7df2f88e056.
The only compiler error was at source line 59: the induction tail has type
List (Literal α), and field notation attempted to resolve nonexistent List.eval.

The one-line repair explicitly calls
`CNF.Clause.eval (fun i => literalValue assign (substitution i)) rest`.
Pinned Std source confirms the assignment-first, clause-last signature. All other
source bytes, eleven public statements, definitions, concrete clauses and axiom
prints are unchanged. The corrected source is 10,535 bytes, SHA-256
476a78faecb4e67ba4836b6d0e5242750a40ddc5f885eaef35294283cf1e91db.
Its independently reviewed source packet manifest is
cb23eb0ee1acb991dd4ab2981e06c806fc9db625781cb92ef790801a82e3f308.

The raw failure, readback, run/job identity, and artifact-integrity report are
retained. The report binds the actual 919,357-byte artifact ZIP SHA-256
683c47a97d725d5b9aab63e578d6424916f025745d661a5c26ec53d89ceb91c0.
Root archives the binary separately. Earlier complete-request failure remains
explicit; no prior receipt accepts the corrected source.

## Identity and runtime

| Field | Value |
|---|---|
| Branch | `verification/math-fleet/20261204-c3333-53e3f53c6189` |
| Prefix | `verification/math-fleet/20261204T0010Z-c3333-53e3f53c6189/hosted-lean-signed-gates-v2` |
| Workflow | `.github/workflows/c3333-signed-gates.yml` |
| Workflow name / job | `C3333 signed gate assembly` / `helpers` |
| Concurrency group | `c3333-signed-gates-53e3f53c6189` |
| Audit module | `A214294IndependentHelperAudit` |
| Kind / revision | `hosted_signed_gate_assembly` / `2` |

The driver differs from signed V1 in exactly three places: the new source hash,
revision 1 to 2, and corresponding request-validation label. The shell is exact.
The entire workflow differs only in the packet prefix, preserving its eleven
exact trigger paths, permissions, concurrency, finalizer and artifact behavior.
The separate bridge V5 packet and workflow remain untouched.

Compiler commands, pins, source policy, cgroup diagnostics, dependency scheduling,
partial-audit handling and strict acceptance logic are unchanged. The shared
source budget remains 1,320 seconds, with 180 seconds reserved for audit inside
the 1,500-second absolute budget. SignedGateAssembly retains its 300-second cap.
Acceptance requires five exact source successes, all-module audit scope and exact
inventory, 54 distinct reports and only propext, Classical.choice and Quot.sound.
Any incomplete pass remains nonzero. The finalizer preserves failure and emits
the actual bounded receipt bytes with matching Base64, SHA-256 and length.

## Scope and preparation

The source proves signed substitution, local gate arithmetic, conjunction
assembly, and one exact saved gate with repeated/complemented inputs. Weighted
network telescoping, fresh auxiliary extension, complete physical CNF semantics,
finite refutation and the official target remain separate obligations.

```sh
python3 -B hosted-lean-signed-gates-v2/review/static_check.py --packet hosted-lean-signed-gates-v2 --check-manifest
```

Focused checks verify the exact one-line source repair, unchanged 5/54 inventory,
four prior successes, genuine failure/artifact evidence, whole runtime/workflow
delta and frozen manifests. No historical controls are rerun. No Lean, solver,
network, Git write, target-state change or launch occurs during preparation.
The new source remains uncompiled; official/full-target/publication-ready flags
remain false. Root owns launch after the independent closing review.
