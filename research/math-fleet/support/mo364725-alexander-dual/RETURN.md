# Signed relative chains and Alexander-dual cochains

## Returned result

At source commit `a5bace9568e66b0e7533790b2c9aab894035f177`, the signed complementary transform intertwines the registered integral simplex boundary with the augmented simplicial coboundary. The quotient by the submodule of chains supported in the augmented primal family is linearly equivalent to the dual cochain module in every fixed cardinality. The induced differential on each relative class sends any representative to the class of its registered boundary. The comparison includes the empty face. The chosen sign equals the factor in Björner and Tancer, Lemma 2.1, after replacing their one-based labels by zero-based indices. The quotient calculation formalizes the chain comparison in their proof of Lemma 4.2 in *Combinatorial Alexander duality — a short and elementary proof*. The derivation and the independent mathematical review are retained in [DERIVATION.md](DERIVATION.md). [Björner and Tancer](https://arxiv.org/abs/0710.1172)

The ambient set is `Fin m`. For a primal face with `q` vertices the dual dimension is `m−q−1` whenever its complementary face is nonempty. A surviving full primal simplex gives the augmented empty dual face. The primal empty face is always in the augmented family, so there is no relative coordinate at cardinality zero. If `m=0` the relative group vanishes. `relativeEquiv_mk`, `quotient_mk_eq_iff`, `relativeBoundary_mk` and `relative_boundary_coboundary` identify representatives and both differentials. W01's all-degree spanning-tree transfer is recorded in `cd97f75976c0a8368f0ecf97e35b75cd25c3a37f:research/math-fleet/workers/w01/runs/20261203-9b970b7031c0-mo364725/resume-2316/signed-basis/SIMPLICIAL-TRANSFER.md`. The unrestricted MO-364725 theorem remains under the original worker's separate claim.

| Module | Source Git blob | Source SHA-256 | Audited theorems |
| --- | --- | --- | ---: |
| `SignedComplement` | `87229a191590ec1387f999fac9c3cecf21debfdb` | `ba25893f51b4f6b0019a9b8acb2b3ae8834fcada389b61ecb88b70b8dcb9663e` | 6 |
| `DualRelative` | `b32ab1f665e22a515216353a24d6c33e6dc583b0` | `39d992fa6c05d33e6623b6a5582d5da43aba9739523c9d57e6e1ea2c9c1795a9` | 10 |

## Reproduction and receipt

The artifact records Lean (version 4.33.1, aarch64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release). The checker stages `OMAStatements.S_mo_364725` and both reduction modules from `lefttosolve2/open-math-agents@cad8c3f8ec2d63e4ec3afcaf9b23ff2daf129462`. The original statement is Git blob `94f33fe0d27ee2528a59907c08ccc93217e8ae62`. It uses `google-deepmind/formal-conjectures@9097e2f90e66d2f6244209cb1c07f7120d17ec53` with Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. The workflow checks the manifest SHA-256 `c8ffc0d59f492007162fe54c68396e4b9f2f305fcf69210a7fbaf0b18fcd8cd9`. `SignedComplement` imports the canonical R2 reduction. `DualRelative` imports `SignedComplement`.

```sh
lake build OMAReductions.R_mo_364725_R1 OMAReductions.R_mo_364725_R2
lake env lean -DwarningAsError=true -o .lake/build/lib/lean/SignedComplement.olean SignedComplement.lean
lake env lean -DwarningAsError=true AuditSignedComplement.lean
lake env lean -DwarningAsError=true -o .lake/build/lib/lean/DualRelative.olean DualRelative.lean
lake env lean -DwarningAsError=true AuditDualRelative.lean
```

All five commands exited zero. The two strict support compiles produced empty stdout. Each `Audit*.lean` imports its module and runs `#print axioms` on every public theorem. The checker also scans both submitted modules for forbidden placeholders, custom axioms and opaque declarations. The unchanged canonical statement emits its existing line 53 placeholder warning in the dependency build. Both support modules compile without warnings. Their results do not depend on the open theorem.

GitHub Actions run [47511423624](https://github.com/tharunekam/math-work/actions/runs/47511423624/job/145647326042) emitted artifact `alexander-dual-47511423624-1` (ID `15930008864`, 6408 bytes, SHA-256 `1a10e27914b9e1d4a415a1ba08d0b492932ce20a5c56f1819ccd020c2a817cd0`). The raw ZIP, full checker stdout, command records, source manifests and axiom outputs are archived at `0904ef44139dbe615c0c51c2a8ebef849534b10b:research/math-fleet/support/mo364725-alexander-dual/receipts/47511423624-1`. Each stdout digest is independently checked against its JSON command record.

- `'W112.SignedComplement.weight_eq_index_sum' depends on axioms: [propext, Classical.choice, Quot.sound]`
- `'W112.SignedComplement.complementary_incidence' depends on axioms: [propext, Classical.choice, Quot.sound]`
- `'W112.SignedComplement.weight_square' depends on axioms: [propext, Classical.choice, Quot.sound]`
- `'W112.SignedComplement.signed_insert' depends on axioms: [propext, Classical.choice, Quot.sound]`
- `'W112.SignedComplement.compl_erase' depends on axioms: [propext, Classical.choice, Quot.sound]`
- `'W112.SignedComplement.mirror_boundary' depends on axioms: [propext, Classical.choice, Quot.sound]`
- `'W112.DualRelative.dual_cardinality' depends on axioms: [propext, Classical.choice, Quot.sound]`
- `'W112.DualRelative.mem_supported_iff' depends on axioms: [propext, Classical.choice, Quot.sound]`
- `'W112.DualRelative.signedRestriction_surjective' depends on axioms: [propext, Classical.choice, Quot.sound]`
- `'W112.DualRelative.relativeEquiv_mk' depends on axioms: [propext, Classical.choice, Quot.sound]`
- `'W112.DualRelative.quotient_mk_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound]`
- `'W112.DualRelative.no_dual_basis_at_zero' depends on axioms: [propext, Classical.choice, Quot.sound]`
- `'W112.DualRelative.full_cardinality_dual_empty' depends on axioms: [propext, Classical.choice, Quot.sound]`
- `'W112.DualRelative.boundary_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound]`
- `'W112.DualRelative.relativeBoundary_mk' depends on axioms: [propext, Classical.choice, Quot.sound]`
- `'W112.DualRelative.relative_boundary_coboundary' depends on axioms: [propext, Classical.choice, Quot.sound]`

Signed by the W112 independent Alexander-dual support worker for generation 1, run `mo364725-alexander-dual-20261205t0924z`.
