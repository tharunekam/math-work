# Native replay of the 149 and 150 cutoff values

The finite calculation uses one exact positive integer obstruction in every leaf. The full assembly target is `Fleet687.Exact149.exact_on_interval`, with conclusion `Erdos687.Y x = 431` for (149 ≤ x ≤ 150). The published benchmark for comparison is [OEIS A058989](https://oeis.org/A058989), term 35. The proof inputs are the local certificates and residue transports.

`export-all.mjs` requires all 173 normalized source classes, all 19 seven-residue representatives and all 86 transports. It rejects a changed source, an incomplete prime split, a non-positive weighted obstruction, an invalid local import order or a duplicate theorem audit. The exact original 431-site witness supplies the other inequality.

`distributed.py shard SOURCES RESULT CHECKER 8 INDEX` invokes the original checker on the three common imports and the leaf modules assigned to one batch. Compilation uses the upstream Linux Lean 4.33.1 kernel at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. A batch retains original commands, individual source and object digests, compiler output and axiom reports.

`distributed.py join SOURCES RESULT CHECKER 8 BATCHES` validates all eight original archives, checks the common imports agree, and compiles every remaining declaration, including the conversion to the original Formal Conjectures definition of `Y`. The join requires a nonempty object and an accepted axiom report for the final theorem. A numerical certificate or a partial batch does not populate `complete.json`.
