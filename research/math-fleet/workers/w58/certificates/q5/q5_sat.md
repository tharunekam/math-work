# The five-cube with a prescribed empty square

The square through vertex zero in directions zero and one can be empty in a square-free five-cube with 55 retained edges. Requiring 56 retained edges makes the associated CNF unsatisfiable. The Python verifier has replayed every step of the certificate, including its trimmed version. The Lean declarations are staged for the pinned checker. A successful Lean run and its axiom readback are required before recording kernel verification.

The 80 edge slots are ordered by direction, then by increasing lower endpoint. Slot zero is the least significant bit. The retained mask `bddee77b53cf6ff8f69c` has face counts `[1, 7, 3, 69, 0]` by number of retained sides, with the prescribed face empty. `CubeSatQ5.lean` checks this witness by enumerating coordinate pairs and lower vertices.

Each primary Boolean variable means that its edge is missing. Every square supplies a clause containing its four edge variables. Four units require the prescribed square to be empty. An auxiliary variable for prefix length `i` and threshold `t` means that at least `t` of the first `i` edge slots are missing. The carry, singleton and increment clauses are implications satisfied by the actual prefix counts. Finally, retaining 56 of 80 edges allows at most 24 missing edges, so the final threshold 25 is false. `satisfying_extension` in `CubeSatQ4.lean` constructs this assignment for any proposed counterexample, and `layoutOK` checks that the numeric variables recover their stated meanings. Both the Python solver input and the Lean checker use this ordering.

CaDiCaL 2.1.3 emitted 46,143 RUP clauses. `prepare_q5_lrat.py` retained the transitive dependencies of the final empty clause, removed the deletion instructions and renumbered learned clauses consecutively. Its second replay checks each propagation hint under the negation of the claimed clause. The resulting proof has 28,399 additions. Its last clause has ID 31,859. The XZ archive contains 929,044 bytes and expands to 4,265,716 bytes. The file hashes and checker counts are recorded in `q5_empty56_lrat_receipt.json`.

Keep `CubeSatQ4.lean`, `CubeSatQ5.lean`, `cube_sat_replay.py`, `prepare_q5_lrat.py`, and `q5_empty56.lrat.xz` together. Run the following from their directory.

```sh
python3 prepare_q5_lrat.py check
python3 prepare_q5_lrat.py lean /path/to/a/pinned/formal-conjectures-checkout
```

The second command uses the existing Lake environment of the supplied checkout. It stages both sources, the expanded proof and a generated `CubeSatQ5Trace.lean` containing arrays of LRAT actions. It compiles Q4, the generated data and Q5 in that order with `-DwarningAsError=true`. `CubeSatQ5.lean` applies the standard library's generic LRAT soundness theorem through `KernelRup.sound`. The shared converter verifies clause literals by list traversal so the kernel can evaluate the certificate without a platform-dependent hash table. All three Q5 declarations print their axioms. The working verifier uses `formal-conjectures` commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53` and Lean 4.33.1, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`.

To recreate the archive in a fresh copy of the helper directory, run the generating command below. Checking an existing archive needs only Python's standard library until the Lean build starts.

```sh
python3 prepare_q5_lrat.py pack --cadical /path/to/cadical-2.1.3
```
