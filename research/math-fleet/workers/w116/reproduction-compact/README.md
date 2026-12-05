# Reproduce the compact Erdős 107 H2 batch

Each gzip/base64 witness records geometric clause codes, integer clauses and positive LRAT hints. These records were decoded from the four accepted compact Lean files. They preserve the SAT witnesses independently of their Lean syntax. The larger original packet has a separate from-scratch solver reproduction in the sibling reproduction directory.

Run rebuild.py with an empty output directory, the pinned parent reduction and the credited sibling template. It enumerates the full 146,338 geometric constraints in each case, recovers every original clause from this enumeration, and checks strict sequential unit propagation to the empty clause. It generates the ordinary tree-encoded Lean source, serializes the kernel decision proofs, and compares every file to the compact submission manifest. A separate payload decoder replays the serial source. The reduction is rebuilt directly from the pinned parent statement.

The support modules, template Git identity, complete upstream URLs and parent checksum are pinned in the sibling reproduction directory from worker commit 58b39e9fe111e50d199ecae02d2c2637fb6172c3. The template is credited to @bajisci, the parent reduction to @paulogeyer.

```sh
python rebuild.py /tmp/erdos107-compact \
  --support ../reproduction \
  --parent /path/to/parent-reduction.lean \
  --template /path/to/credited-sibling.lean
```

The optional --extract mode regenerates the normalized witnesses from the published Lean files. The ordinary reconstruction reads only the four supplied witnesses, the pinned parent and template, the manifest and the generator code.
