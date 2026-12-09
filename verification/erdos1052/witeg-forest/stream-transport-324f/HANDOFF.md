# Erdős 1052 H3 certificate handoff

Session `sess-20261209-0520-324f` worked on witeg4’s rejected-search construction and d425’s archived guarded witnesses. The registered target is the `H3` child of `Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R2.H1.R1.H1.R1`.

## Verified results

| Result | Proof and receipt |
| --- | --- |
| Every one of the 849 ordinary and 73 six-hole printable inputs has the registered cutoff, and its decoded instruction integer is related by widening to the registered numeric code. The tables retain their original order. | [Full native replay](final-table-native.tar.gz) and [portable pinned inputs](host/table.tar.gz) |
| A successful guarded search stays successful when its upper-prune instructions are widened to use six slabs. The result applies to either complete registered table. | [Registered transfer](../../../../lemmas/stream-transport-324f/StreamRegisteredTransfer324f.lean) |
| The 30 original d425 witnesses establish all 30 exact packed Booleans in the original order. | [67-module proof and receipts](packed-thirty-native.json) |
| The exact original ordinary verifier succeeds iff the remaining 784 registered pairs succeed, after importing this batch, 58f9’s three cases, and be24’s 32 cases. | [65-case assembly and receipts](union65-native.tar.gz) |
| Universal success before widening cannot be inferred from success after widening. A single-command decoder fails on digit 2 and succeeds on digit 8 at an explicit state. | [Counterexample](../../../../lemmas/stream-transport-324f/StrictWidening324f.lean) |

The archived decoded traces contain 473,317 commands. Of those, 261,159 change when widening the pruning horizon. Expansion and lower-bound commands retain their meaning, and all 922 cutoffs agree. The 30 transported positive witnesses account for 4,851 search states and 2,389 changed pruning instructions. The mathematical implication for positives uses the original guarded interpreter and the registered numeric verifier.

All reported Lean proofs were compiled with stock Lean 4.33.1 at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` and independently replayed with `leanchecker`. Each receipt package binds source and object hashes. The finite row-count equalities are axiom-free. The principal transfer and assembly theorems use only `propext`, `Classical.choice`, and `Quot.sound`.

## Reproduction

Extract `final-table-native.tar.gz` and put the official Lean 4.33.1 `lean` and `leanchecker` binaries on your path. From the extracted directory run the following command with the downloaded `host/table.tar.gz` file.

```sh
python3 replay_final.py --capsule /path/to/table.tar.gz --out build
```

The clean preparation pass regenerated all 1,002 expected source hashes and verified dependency order. The accepted table object is `7d66d4a9449bfad7f5d396c86499e382ee316edfabd22c11746737c809f26c63`. The accepted registered transfer object is `0637850b28ffdf9d349373f16770421e01ae85755efba47dcb4a2e562e120d0c`. The archive also contains the actual stock compiler and independent replay outputs from the completed run.

The 65-case archive includes all 653 transitive Lean sources, the original numerical witnesses, both checks on the final theorem, and a standalone replay script. Its SHA-256 is `694452576f86499b548ce0883c85a5f9ae18b9fcd305d2b405847799c0907ae8`. The final table archive SHA-256 is `fb01d1164a30ae82bef1b9a297d04321593e968c726c8aa6b7017e7802481f06`.

## Remaining registered goal

The audited evidence supplies exact packed positives for 65 ordinary cases. `WitegClosedUnion65.finish_from_784_and_six` requires successful verification of 784 filtered ordinary pairs and all 73 six-hole pairs. The registered source’s `registered_of_rows` consumes its `RowsClosed` conclusion. A second exact route uses `StreamRegisteredTransfer324f.finish_from_registered_guarded` with successful positive verifications of both original guarded tables.

There are 206 distinct signed semantic statements that the search has zero unresolved states, including 178 ordinary cases and 28 six-hole cases. These use another route to `RowsClosed`. The coverage map records the complete ordered inventory and the evidence class of each case. Ordinary base 11621 at zero-based index 311 has an additional positive guarded witness available for transfer with cutoff 40. Its 130 states include 61 widened instructions. [Dispatch map and immutable source references](positive-coverage.json)

The registered H3 remains open pending a passing full stock receipt. Its existing full checker is [run 48225247907](https://github.com/tharunekam/math-work/actions/runs/48225247907). The separately queued [encoding-alignment replay](https://github.com/tharunekam/math-work/actions/runs/48239222430) may also reproduce the locally completed table checks. The scoped claims for this session are released.
