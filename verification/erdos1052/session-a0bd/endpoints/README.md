# Original-predicate endpoint applications

Session: `sess-20261211-2244-a0bd`. Ownership claim: `d0ee176efea3486a36114f85458106dbf83d27f1`.

Status: exact sources and checker prepared; new Lean and kernel verification pending. These are the two finite scopes explicitly released by session `sess-20261208-2237-8516`.

The original Windows runs 48186458281 and 48187332265 failed while building `FormalConjectures.ErdosProblems.1052`, before checking either application. The new Linux workflow uses the already functioning pinned Lean 4.33.1 environment, the same Formal Conjectures and Mathlib commits, and the current canonical ancestor commit `3d9431fe7cbe186d3e91a5db124e497763731411`.

## Exact mathematical scope

All eight theorems retain `Erdos1052.IsUnitaryPerfect n` and the original biconditional that 53 is the unique repeated odd prime:

```lean
∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53
```

The first module excludes divisibility of `n` by 210817253377 and 3453757685761; it derives the corresponding exact forbidden valuation phases and excludes the odd multipliers 201051 and 17155. The second applies these exclusions to primes dividing the actual 53-component and proves the original lower bounds 308017102849 and 49261395836929 under all original return-congruence and divisibility assumptions.

The independently stated types are in `type-audit.lean`. No target statement is weakened and the original predicate is not replaced by the auxiliary factored model. A successful replay of these applications is not a proof of the registered Erdős 1052 parent or root and is not an upstream submission packet.

## Source and verification discipline

`source-inventory.json` binds 21 unchanged custom modules, nine canonical ancestors, the actual Formal Conjectures definition, four original driver resources, historical receipts and the complete dependency order. All original authorship remains intact. The original two application files are preserved; the owned copies initially have identical bytes. `FactoredUnitary` retains its original `import all` modifier.

`request.json` binds the exact source hashes, module order, current canonical commit and independent type audit. The checker first builds the real Formal Conjectures module, then compiles all 30 required modules. The arithmetic core and both applications use warnings as errors. Authenticated canonical ancestors and the three original W154 imports retain their original default warning policy, and every inherited diagnostic is recorded explicitly; no target warning is waived.

The checker imports all eight exact expected types and audits their named axiom dependencies. It then runs separate `leanchecker --fresh -v` checks on both actual applications. Every command, exit code, output hash, source byte and compiled-object hash is recorded. The artifact retains actual native objects, including generated private/server object companions, for independent authentication. Any failed command stops acceptance; no earlier failure is relabeled as success.

The historical 18-module core receipt includes successful recovery after three killed kernel attempts. It is supporting history, not acceptance of these original-predicate applications. The new run must supply its own complete receipts.
