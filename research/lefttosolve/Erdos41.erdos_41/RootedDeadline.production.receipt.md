# Hosted production certificate for the prescribed-prefix reduction

[GitHub Actions job 145657406384](https://github.com/tharunekam/math-work/actions/runs/47514613397/job/145657406384) compiled the production adapter files at work-branch checkout `30f01060ffff809c3c38ea96002938770f721a2a`. The checker used FormalConjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, and declared

```text
Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)
```

The workflow ran the following command once per module, using the pinned Lean binary.

```sh
"$leanbin" -Dexponentiation.threshold=32768 -o "$module.olean" "$module.lean"
```

Both adapter compilations completed with the following module digests and complete theorem audit output.

```text
Compiling StructuralUpstream
63ecda79bcde4b1c64a17fb0fe8743f2478c12c1e794f01de41d079c73e01527  StructuralUpstream.lean
'Erdos41.circuit_bound_of_upstream' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos41.list_B3_iff_upstream' depends on axioms: [propext, Quot.sound]
Compiling RootedDeadline
d40211388c18487ec9d08c81ebfcccb706c9c7fce0b9477e55d7fa0c4ba59295  RootedDeadline.lean
'Erdos41.PrefixSearch.root_iff_prescribed_prefix' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The aggregate workflow exited with status 1 because this earlier checkout still contained the card coercion error at `CollisionProjection.lean:58`. It ran all module invocations before testing the aggregate status, so both successful adapter compiler outputs are present in the job log. The corrected projection is tracked separately. These adapter results do not establish the unrestricted density theorem.
