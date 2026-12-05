# MO-364725 finite dual geometry return

On the original ground `Fin m`, augment each registered complex by adjoining the empty face. The complement construction is involutive, reverses inclusion and preserves downward closure. When `m = n+d+2` and `0<n`, `W112.DualShape.geometryEquiv` is a checked equivalence between downward-closed dual candidates inside the dual of the input and registered primal extensions containing the input with full lower skeleton. The candidate fixes all faces through cardinality d on the dual side and permits no faces larger than d+1. The original top face witnesses exact primal dimension. The forward map is the literal de-augmented dual. Both inverse laws hold. A separate acyclicity hypothesis at the candidate yields the registered extension conclusion.

The prior all-degree mathematical transfer belongs to W01. This support verifies the finite candidate correspondence, including the empty-face convention. The original continues under W112 generation 2. [Parent intake](https://github.com/tharunekam/math-work/blob/de843324194f78e84d4a30ad0c56c6a404617b3c/research/math-fleet/workers/w112/gen2/DualExtensionShapeIntake.md)

## Source and checker

The completed source commit is `b07daa82b24db948e4c6a05af6dd1b77f9deff8d`. Its Git blob is `36fd32000f6c81309d82a11a80c3a84c2b3de6ce` and its SHA-256 is `ed16e844b10c4006feb86e2e167cffd2c9a7d5cb9b97b544473774c3a7aeab40`. The registered source base is `cad8c3f8ec2d63e4ec3afcaf9b23ff2daf129462`, statement blob `94f33fe0d27ee2528a59907c08ccc93217e8ae62`. The canonical statement and both reduction blobs were independently read back unchanged on upstream main `3125ce00f152c6dfbbb28ca167200036ae96dfe9`. The build used formal-conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` and Lean (version 4.33.1, aarch64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release). [Checked source](https://github.com/tharunekam/math-work/blob/b07daa82b24db948e4c6a05af6dd1b77f9deff8d/research/math-fleet/support/mo364725-dual-shape/DualShape.lean)

```sh
lake build OMAReductions.R_mo_364725_R1 OMAReductions.R_mo_364725_R2
lake env lean -DwarningAsError=true -o .lake/build/lib/lean/DualShape.olean DualShape.lean
lake env lean -DwarningAsError=true AuditDualShape.lean
```

All three commands returned zero. The strict source compile had empty stdout. The exact declarations audited in `W112.DualShape` were `mem_dual`, `dual_involutive`, `dual_antitone`, `dual_down`, `augmented_down`, `registered_complex`, `registered_augmented`, `complement_card`, `forward`, `full_below`, `reverse_geometry`, `forward_roundtrip`, `reverse_roundtrip`, `registered_conclusion`, `geometryEquiv_apply`. Each reported exactly `[propext, Classical.choice, Quot.sound]`. The upstream open-statement module emitted its existing placeholder warning while building canonical dependencies. [Verifier](https://github.com/tharunekam/math-work/actions/runs/47509839143/job/145642357732)

The independent readback verified the archive length, digest, ZIP integrity, filename set, compile exit codes and stdout digests. GitHub artifact 15928763804 contains 4955 bytes, with SHA-256 `5afc3a149a694d287318470b3cdf8fc416caaf56b324db86e6f567077b664470`. The exact ZIP bytes have Git blob `d713bc59416a49c4b520940c0beef8fa4e8d9c95` and are durably checked in at `9a46c0d02ce09b952d825b8929e35732c9a8c44e` alongside the individual audit and source records. [Exact checker ZIP](https://github.com/tharunekam/math-work/blob/9a46c0d02ce09b952d825b8929e35732c9a8c44e/research/math-fleet/support/mo364725-dual-shape/receipts/47509839143-1/checker.zip)

Signed by `mo364725-dual-shape-20261205t0939z`, generation 1, December 5, 2026 UTC. Registry acquisition `55dc0c0714ba0b3d4159b6e3dbf5ef9387999289`, fenced renewal `b7dea1045bae4a37854dee95baa32a48e00cbca3`. The parent can now accept this scope.
