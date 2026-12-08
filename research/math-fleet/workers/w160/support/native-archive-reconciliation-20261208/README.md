# Native proofs for 988 ten-class simplices

The pinned worker ledger at 5fea72e026cb2478884322aa310bc4f8d81a6fcd records 970 distinct cells of graph 735071281600. This audit authenticates 18 additional cells using the original archives from three GitHub Actions runs. Nineteen individual declarations passed. Root 152 already belongs to the earlier ledger. The new count is **988 of 1,006 native-checked real simplex theorems** on this ten-class graph.

The 12 original ZIP files match the recorded GitHub digests, totalling 239,133,047 bytes. Every one of the 3,419 members was covered by its archive digest or checksum manifest. The audit checks 1,139 recorded commands and 1,015 module records, including a separate failing support module in run 47642464931. In that job, root 617 compiled and passed its fresh import with the three permitted axioms before the unrelated TenSupportTable compilation failed. The final fresh declaration and its split modules had empty diagnostic logs for every included root. Warnings from older shared dependencies are itemized.

The ten packed vertices of each accepted declaration were compared to the original triangulation. Every fresh type and its complete axiom trace is recorded in `authenticated.json`, together with the original command and source/object digests. The 18 outstanding IDs are listed there. The combined ten-class theorem and the larger registered sixteen-class theorem remain separate obligations.

## Replay

For each record in `archive-run-records.json`, download the original artifact from GitHub by its integer artifact ID and save the exact ZIP to `<directory>/<run-id>/a<group-number>.zip`. Copy `archive-run-records.json` into that directory. Use the original worker files `vega16/ten/polytope.json`, `vega16/ten/triangulation.json`, and `verification/original-native-47639742380/group-0/native-970.json` at the immutable ledger commit above. Copy those three files into the same directory using their basenames. Run `python3 verify.py <directory>`. The script authenticates and inspects the existing Lean runs. It requires only the Python standard library.
