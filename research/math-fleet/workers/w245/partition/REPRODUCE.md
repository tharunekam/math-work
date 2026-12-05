# Reproduce the four Erdős 107 H2 cases

The registered parent is @paulogeyer’s reduction in upstream PR 168722. The partition tests the two additional orientations at (10,11,12) and (13,14,15), in that order. Its four leaves correspond to false/false, false/true, true/false and true/true.

The geometric chain lemmas and colex index come from @bajisci’s upstream PR 177692. W116 supplied the geometric clauses, packed-table format, sound RUP replay and serial kernel checks. W245 supplies the H2 signs, their four-case partition and one separately checked refutation per case.

Use Python 3. Set `W116` to `research/math-fleet/workers/w116/reproduction` in `tharunekam/math-work` at commit `a4061ba64cc0b763cf013d336594c2ce78c68a59`. Set `PARENT` to the upstream reduction ending in `H3.R1.H4.R1.lean`, Git blob `fed3527ea7c3182327813dc1d80cbc78b6fcfbeb`. Set `SIBLING` to the upstream proof ending in `R2.H2.R1.H1.R1.H4.lean` at commit `7aef0e461ec16b0d73796db8759a35dec73cdb99`, Git blob `3f0f3134f0b5d8bfdc6ad5ebfc51c77e001cfd15`. Set `SOLVER` to the directory containing the four W245 `w116-hN.lrat.gz` traces. From the directory containing `H2.json` and the two Python programs, run

```bash
set -eu
target=Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H3.R1.H4.R1.H2
python3 partition_h2.py "$PARENT" rebuilt
for i in 1 2 3 4; do
  python3 render_h2.py "rebuilt/cases/H$i.json" "$SOLVER/w116-h$i.lrat.gz" \
    "rebuilt/proofs/$target.R1.H$i.lean" --parent "$PARENT" --support "$W116" \
    --template "$SIBLING" --receipt "rebuilt/receipts/H$i.json"
done
```

The renderer checks the exact parent, sibling and support-file identities. It reconstructs the geometric clauses from all 560 triple signs, computes the dependency closure of the empty clause, and strictly checks each ordered positive RUP step. It then decodes the emitted Lean source and checks the geometric rules, learned clauses, and antecedents again. All four files must be at most 524,288 bytes. The native receipts record each file’s exact byte length and identities. The Lean sources contain the W116 soundness theorems and kernel proofs for all rows. The upstream stock checker supplies the formal verdict on the five submitted sources.
