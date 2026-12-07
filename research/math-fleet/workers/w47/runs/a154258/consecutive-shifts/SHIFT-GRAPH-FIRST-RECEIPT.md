# First concrete state in the linked graph

Source base 3c628765f7dac5b63c17b0835ae81e0ffedf02d6 at the eight-row generator. This checks the stored first state, its two successor indices and both transitions through the actual table spanning all 19 compiled data modules. The theorem is `tested 0 = true`.

```text
Lean 4.33.1 (commit 819816b2e0a3)
lean -j1 --root=. -DautoImplicit=false -o ShiftGraphFirst.olean ShiftGraphFirst.lean
'SunA154258.ConsecutiveShifts.Graph.first_verified_edge_pair' depends on axioms: [propext]
exit 0
SHA256(ShiftGraphFirst.lean)  = 4f44c55210b9d2565fe793b010197583625a320cf231797f4edc399f63a03b72
SHA256(ShiftGraphFirst.olean) = b64334cc5a5648225494e662d1af9c8ea4ca24d188218504fd0a5970bcae1bf1
SHA256(ShiftGraphFirst.log)   = 452571cf5f26cf7882f7212ec3cac986956379e87ee61c5a8ef5417921420345
```

The separate all-state check remains pending. The two current prefix source repairs address a reflexivity subgoal and a core-only Fin equality lemma. They have independent rechecks in progress.
