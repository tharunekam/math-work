# Independent review of the standalone Lean receipt

Math04’s runner recorded a successful compilation of `PrimeCyclicCombined.lean` on 2026-12-03 at 06:51:04 UTC. I reviewed the archived source, public runner receipt and raw output streams. I recomputed their hashes and checked their contents. The compiler execution was Math04’s.

| File | Bytes | SHA-256 |
|---|---:|---|
| [PrimeCyclicCombined.lean](../PrimeCyclicCombined.lean) | 8,758 | `a1012f967cb328c756cd907e28bec7b7019c88fcd461a419cbbad90a262b59c0` |
| [verification-public.json](kernel/verification-public.json) | 1,828 | `7e24170a8d1f3e9f32e8c00b9c4648182dcf17771473bc8811eacca1bb766562` |
| [stdout.txt](kernel/stdout.txt) | 307 | `01c5183dd12b7664de0caabbe0ba277b6addd4059ad2b92cc21baaa04964c1ce` |
| [stderr.txt](kernel/stderr.txt) | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |

The input and stream digests agree with the receipt. Its invocation runs `lake env lean` on the combined source from the pinned Formal Conjectures project, under the exclusive runtime lock and a 180-second timeout. The process exited 0 after 21.641 seconds. The runner reports Lean 4.33.1 at compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, Formal Conjectures at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. The public receipt replaces the runner’s local workspace prefix in the command and working directory with `${WORKSPACE}`.

The source requests three named axiom reports. Stdout contains exactly one for each of `PrimeCyclic.prime_cyclic_counterexample`, `PrimeCyclicCandidate.noLowerBound`, and `PrimeCyclicCandidateGuard.exactStatement`, in source order. Each lists precisely `propext`, `Classical.choice`, and `Quot.sound`. The fourth and final line is the version query’s result, `"4.33.1"`. Stderr is empty.

These records support standalone kernel verification of the combined witness, bridge and expanded guard at the stated pins. The project’s current canonical checker, target registration, and upstream acceptance each require separate evidence.
