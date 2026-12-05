# Signed face transpose on actual finite simplices

W112's independently fenced physical-transpose support returns eight kernel-verified theorems. For each finite ground set and grade the boundary of a chain on the actual retained faces and the coboundary of a cochain on the same faces are adjoint under the finite integral coordinate pairing. The apex ordering and every physical boundary sign use the exact original `OMA.S_mo_364725.bd`. Both maps are defined on literal finite coordinates. The statement includes the augmented empty simplex and grades where the coordinate types are empty.

The proof source is `1bd29e23b08c9b7057e4d1666a1a16de701e0ee9` and the checked workflow source is `326809a3df15032d7baa213888e8f0fcdd677cec`. The two source Git blobs are `5b81fe00ef8f0a3734dd96e6b91bbb3ab6d76518` and `d89139bc28056033e6bb509a419d2217c269549d`. Their respective SHA-256 values are `570df4ea1089ec2dec9ac972d3b2d82270a95605809791bebcd55ef235509cea` and `3336927b26b20b80ebb9447a68e4148c189d92d50d5a16452d2f8e3ad17ea72b`. The build stages upstream main `3f06ac2b851156cf0b65368ab2365f397daa8cc5`, statement blob `94f33fe0d27ee2528a59907c08ccc93217e8ae62` and the signed relative prerequisites at `a5bace9568e66b0e7533790b2c9aab894035f177`. Formal-Conjectures is pinned to `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, Mathlib to `0df444a360eaa60ab8c11dca51a86af692955474`. Lean (version 4.33.1, aarch64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release).

All nine recorded commands returned exit status zero. Both new strict module compiles have empty stdout. The exact invocation, full stdout and its digest for each command are in the [immutable receipt](https://github.com/tharunekam/math-work/tree/685a2e204cd335abebb4d4a31c761572f788e986/research/math-fleet/support/mo364725-signed-face-transpose/receipts/47513227829-1). The authentic 7924-byte ZIP is artifact 15930249714, SHA-256 `e15d93bca57b1d3808322850d5d1564534545d46abd7856ae4b19e9f7c647525`, emitted by [run 47513227829](https://github.com/tharunekam/math-work/actions/runs/47513227829/job/145652989803).

```text
'W112.SignedFaceIncidence.coboundary_delta_insert' depends on axioms: [propext, Classical.choice, Quot.sound]
'W112.SignedFaceIncidence.boundary_delta_transpose' depends on axioms: [propext, Classical.choice, Quot.sound]
'W112.SignedFaceTranspose.physicalBoundary_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
'W112.SignedFaceTranspose.physicalCoboundary_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
'W112.SignedFaceTranspose.extend_basis' depends on axioms: [propext, Classical.choice, Quot.sound]
'W112.SignedFaceTranspose.incidence_transpose' depends on axioms: [propext, Classical.choice, Quot.sound]
'W112.SignedFaceTranspose.physical_adjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
'W112.SignedFaceTranspose.physical_adjoint_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
```

This completes the physical transpose interface. W112's original and its universal existence obligation remain open. Signed by `mo364725-signed-face-transpose-20261205t1058z`, generation 1.
