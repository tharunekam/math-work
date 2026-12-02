# Reproduce the Lean checks for A070251

Use a fresh extraction of this packet on a machine with Git and elan. Open a terminal in the directory containing `lakefile.toml` and `lean-toolchain`. These commands describe a fresh local replay. The earlier certificate compilation and proof audits have their own logs in the packet.

## Resolve the pinned dependencies

The toolchain file selects Lean 4.33.1. The Lake configuration selects Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. A first-time setup needs network access for the toolchain, dependency checkouts, and compiled Mathlib cache. A machine with these dependencies already cached can reuse them. [elan setup](https://github.com/leanprover/elan)

```sh
elan toolchain install leanprover/lean4:v4.33.1
lake update
lake env lean --version
git -C .lake/packages/mathlib rev-parse HEAD
lake exe cache get
```

Check that the reported Lean version and Mathlib commit match the pins above.

## Compile and audit

```sh
lake build A070251 OMAStatements.S_oeis_a070251
lake env lean PositiveGuards.lean
lake env lean verification/independent/Audit.lean
```

The build compiles the standalone certificate and the unchanged canonical problem statement. `PositiveGuards.lean` checks by reflexivity that the certificate's product is the canonical product. It restates the positive claims and the divisibility equivalence using the canonical definition, then prints their axiom dependencies. `Audit.lean` checks the stated results against separately written types and prints the dependencies of the combined resolution.

The upstream statement contains a single `sorry` in `OMA.S_oeis_a070251.main`, so compiling that declaration can produce a warning. The guards use only the canonical product definition. The original conjecture theorem never supplies a premise. Lean's `#print axioms` reports transitive dependencies. Check that both audit commands succeed and that every displayed declaration depends on at most `propext`, `Classical.choice`, and `Quot.sound`. A dependency on the original placeholder would appear as `sorryAx`.

## Verify the source files

The canonical A070251 statement, `LICENSE`, and `NOTICE` were copied byte-for-byte from project commit `36a1e5b04e2f550804d200ac54ec3d9ad97cba93`. The deterministic assembler in `build_certificate.py` combines the component Lean files into `A070251.lean`. The following SHA-256 values identify the inputs to the replay. [Canonical statement](https://github.com/lefttosolve2/open-math-agents/blob/36a1e5b04e2f550804d200ac54ec3d9ad97cba93/statements/oeis-a070251.lean)

| File | SHA-256 |
| --- | --- |
| A070251.lean | `f04d82248c27f7294f0d877ec67094ab416e6cd1a225a9e991cd9a36a70b7682` |
| PositiveGuards.lean | `b435df10f63c75d9782a8f55d727bded8964e3f674dbb0f165e434e3a6fcb6df` |
| verification/independent/Audit.lean | `9a1685573b47098c7dde31774d03826bee6c4cff94014aa73717fdcfa62c66c1` |
| OMAStatements/S_oeis_a070251.lean | `fdbe58d7a49d5d6bcb4f84f9ada7e8a81861409ddb786ac377ea4dfd4352955f` |
| LICENSE | `cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30` |
| NOTICE | `0860557a923dd5f18620ae27c5c5d1e8d65f57f1c8bacccc069a4151de155dfc` |

```sh
sha256sum A070251.lean PositiveGuards.lean verification/independent/Audit.lean OMAStatements/S_oeis_a070251.lean LICENSE NOTICE
```

On macOS, `shasum -a 256` produces the same digests.
