# Verified core snapshot

The checked core consists of `Witness.lean`, `RealWitness.lean` and `Case24.lean`. Lean version `4.33.1` (commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`) and mathlib `0df444a360eaa60ab8c11dca51a86af692955474` built the three modules. The execution used a separate output directory and a shared read lock around Lean. The pinned FormalConjectures checkout is `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. No upstream open declaration is used in these three modules.

In an environment providing the three source modules and pinned mathlib on `LEAN_PATH`, the check commands are

```sh
lean -j1 -o "$out/Witness.olean" Witness.lean
lean -j1 -o "$out/RealWitness.olean" RealWitness.lean
lean -j1 -o "$out/Case24.olean" Case24.lean
```

`JSP801.real_card_bound_of_check` turns the integer-size test into an upper bound on every dissociated real subset of the actual cast finite integer set. `JSP801.arevalo24_check` verifies Arévalo’s previously published twenty-four positive integers using `decide +kernel`. It excludes six-element dissociated subsets. A prize counterexample in this dimension requires 32 positive integers.

Observed axiom reports

```text
'JSP801.real_card_bound_of_check' depends on axioms: [propext, Classical.choice, Quot.sound]
'JSP801.arevalo24_check' depends on axioms: [propext]
```

The follow-up wrapper over `Erdos963.f` and its signed 48-element regression have a separate verification record once compiled; they are not included in this core snapshot.
