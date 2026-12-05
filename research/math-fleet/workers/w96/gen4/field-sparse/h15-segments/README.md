# Segmented H15 regular graph certificate

The first H15 regular-packet job regenerated the exact Lean source from the input marks. GitHub reports that the job failed on December 5, 2026. At 18:52 UTC its compilation step still had no completion, the artifact upload was pending and the log service returned `BlobNotFound`. The cause of the job failure is undetermined. The control and H10 regular legs succeeded. [Original run](https://github.com/tharunekam/math-work/actions/runs/47529154021)

The two scripts here produce and compare 48 smaller Lean modules from the authenticated H15 source. Seven modules contain the packed integer tables with binary search over their word indices. The four predicate families retain the original 1,034 proof declarations verbatim and cover 131,869 rows. Only the grouping and word selection change. The last module states the original theorems for regular Sidonicity, coverage of the input list, and rejection of regular sum representations. The generated modules still need a completed Lean kernel check.

Run these commands from the repository root at the current commit, replacing `OUT` with an empty output directory and `HERE` with the directory containing this document.

```sh
SRC=research/lefttosolve/Erdos1191.erdos_1191.parts.i/w96/gen4/field-lemmas/packets/W96H15Regular.lean
python3 "$HERE/segment_regular_packet.py" "$SRC" "$OUT"
python3 "$HERE/verify_regular_segments.py" "$SRC" "$OUT"
```

The independent parser checks the tree against every original packed word and compares 199,960 decoded entries including padding. It checks the exact text of all original row checks and concluding theorems. The JSON receipt records the original workflow state and the replay hashes. These finite checks concern one 32,769-mark prefix.
