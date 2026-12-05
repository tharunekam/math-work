# Mandatory native hosts for residual two-host choices

These certificates assume bare specimen 323 and the signed defect D(1297)=1834. Each row is one physically specified secondary 27-point vector plane for the compulsory orbit with sum 850. A row index is zero-based in the 529-row catalogue.

For the first 48 nonunique positions, 21 earlier direct incidence arguments and two earlier complete tertiary cases excluded 23 positions. Each of the other 25 has a positive certificate here. Together these cover [0,48) completely. The 25 new rows required 34 complete native-host partitions and 4,847 physical off-line joins. The snapshot retained 176 possible pairs and 56 possible secondary sums globally. See `lower-000-047-complete.json` for the exact component commits and conditional bitmap hash. Later independent waves have separate per-row records.

For a single required original native line, the archive enumerates all 121 vector 3-spaces through its vector 2-space and all 108 signed tables with the correct prescribed local sum. Before accepting a space-level conflict, the checker verifies the stated projective directions or the literal physical points in its coset. Every table-level witness checks a prescribed cell, a certified physical exterior, an incompatible required triangle in a coset, or a collinear triple of short directions. All passing physical signed tables are compared to a second enumeration using a different choice of representatives. The checker rebuilds the 3,744 balanced templates. It also checks that the fourth point of every projective long-line support is nonshort.

A surviving signed table may still generate a component of more than 24 off-line points in one pencil. Every archived obstruction carries its line and a connected list of joins. The checker verifies all its endpoints, the permitted signed completions, any supporting vector coset or translated compulsory fragment, and the distinct final points. If individual tables survive in two or more native supports, the verifier explicitly enumerates their Cartesian product and checks one joint physical or short-cap contradiction for every combination. None of the row exclusions assumes other rows fail.

## Original one-wave membership ledgers

Run from the `short-domain` directory of the W102 checkout. Set `w` to a fresh writable directory.

```sh
w=$(mktemp -d)
python replay-signed850-hosts.py --work "$w/cold"
python double-projection/prepare-double-projection.py "$w/cold" . "$w/prepared"
g++ -O2 -std=c++17 double-projection/project-double-incidences.cpp -o "$w/project"
r=38
record="double-projection/refined-native/row-$r.json"
prior=$(python -c 'import json,sys; print(json.load(open(sys.argv[1]))["case"]["prior"])' "$record")
python - "$record" "$w/second.tsv" <<'PY'
import json
from pathlib import Path
import sys
model=json.loads(Path(sys.argv[1]).read_bytes())['case']['table']
Path(sys.argv[2]).write_text(''.join(f'{d} {t}\n' for d,t in model))
PY
"$w/project" "$w/cold/geometry45.bin" "$w/prepared/classes-$prior.bin" "$w/prepared/flags-$prior.bin" "$w/prepared/first-$prior.tsv" "$w/second.tsv" "$w/physical.bin"
node double-projection/refined-native/verify-row.mjs . "$w/physical.bin" "$record" double-projection/local-checkpoints/016-023.json
```

The last argument is the immutable checkpoint for the row's nonunique position. For example, row 45 uses `024-031.json`, and row 64 uses `032-039.json`. The checker accepts the earlier seven-record block, the later compressed blocks, and individual verified receipts. It validates each compressed checkpoint before comparing its physical hash and any conditional signed lines.

## Two restricted waves

For a record with a `physical_prerequisite` object, take the freshly projected membership ledger through two rounds of the stated subset of native and marked vector-host pencils. Recompute the second round from the first round's actual conditional incidence classes and positives. Each fragment is recorded on 2,187 physical points, for 7,612,947 membership flags in total. The 45-pencil post-Horn prerequisite maps, exact two intermediate positive/exterior ledgers, signed tables, and selected pencil list are checksum-bound.

The following JavaScript and C++ routes rebuild the physical inputs independently. The C++ replay holds the reference projector at SHA256 66a51157eaffb3a0ebfa81fc6133a244d7ae02f29b4b6e8b5271ce902d51e299, selects the prescribed pencils, and emits a canonical minimal-index class map at each round. Both routes have to match both intermediate physical SHA256 hashes. The final checker reads the original finite geometry and the complete row certificate.

```sh
r=294
record="double-projection/refined-native/row-$r.json"
node double-projection/refined-native/two-native-waves.mjs "$w/cold/geometry45.bin" "$w/prepared" "$record" "$w/physical-js.bin" "$w/receipt-js.json"
python double-projection/refined-native/replay-two-native-waves.py "$w/cold/geometry45.bin" "$w/prepared" "$record" "$w/physical-cpp.bin" "$w/receipt-cpp.json"
cmp "$w/physical-js.bin" "$w/physical-cpp.bin"
node double-projection/refined-native/verify-row.mjs . "$w/physical-js.bin" "$record" "$w/receipt-js.json"
```

For each file's `separate_descending_exhaustive_shift_confirmation` field, true records an executed second projection with descending line order and direct testing of translated fragments. All 3,481 fragments and every elementary shift implied by each of their known positive points are available to that replay. The off-line compiler is separate from the executed portable projection. Each `operator_pins` pair identifies the published sources. All conclusions remain conditional on this bare specimen and signed branch.
