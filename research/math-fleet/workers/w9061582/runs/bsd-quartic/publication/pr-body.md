This proof closes `WeierstrassCurve.Affine.Rat.weakBSD.R3.H2.R2.H2.R2.H2`, the arithmetic step in @hafidh561’s reduction. From a primitive quartic solution it constructs a rational point whose affine x-coordinate has strictly increasing 2-adic norm under repeated doubling. All these distinct doubles lie among the multiples of the same point, which proves it has infinite additive order. An additive equivalence transports that point to every rational change of Weierstrass variables in the registered statement.

The valuation argument and explicit points adapt @theopavlove’s neighboring canonical proof (`cb7c4478`). The change-of-variables group law adapts @ANaka’s work in #143719 and canonical reduction `69da7aac`. The separate analytic Coates–Wiles step remains open.

### Verification

The unmodified upstream checker accepted the actual fork commit `f7c48e58a9a977b120fe90c7b7f9755f9f8a721f` with exit status 0 and no Lean warnings. The single added file has Git blob `986a25b34bac686eb721ba8d58cfa74c86b5d770` and SHA-256 `e6e7cf3ec19e17d0bd5e21f6afac1ceb34bf8cc45fbf163fe4443aa91d866918`. Its parent is upstream main at `737f550cababfc8a9992fcf91298726a21e97760`.

Lean 4.33.1 (`819816b2e0a3`), Mathlib `0df444a360ea`, and Formal Conjectures `9097e2f90e66` were used. The audit reported only `propext`, `Classical.choice`, and `Quot.sound`.

```bash
OMA_CHECK_GIT_SOURCE=1 OMA_FC="$PINNED_FORMAL_CONJECTURES" bash tools/check.sh proofs/WeierstrassCurve.Affine.Rat.weakBSD.R3.H2.R2.H2.R2.H2.lean verdict.json
```

[Exact command, input hashes, compiler output, and accepted verdict](https://github.com/tharunekam/math-work/tree/a313fad2682520becc8124ed757cbe8d0261325c/research/math-fleet/workers/w9061582/runs/bsd-quartic/verification/fork-f7c48e58a9a977).
