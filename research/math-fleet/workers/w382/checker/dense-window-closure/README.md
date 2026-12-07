# Consecutive dense-window bound

For any four-term-arithmetic-progression-free set of positions in 45 sites, 19 occupied sites in any of its 13 consecutive windows of length 33 imply that the total population is at most 21. Consequently, a half of population at least 22 has at most 18 occupied sites in every such window. At most three occupied sites in the first 12 also forces total population at most 21.

The original strict Lean 4.33.1 check and three axiom audits are stored beside the worker's other receipts. This directory preserves the 204 exact source/object pairs imported by that check. The archive manifest binds both representations of each module. Use the same upstream Lean release for replay.

```sh
python3 recheck.py /path/to/lean-4.33.1-linux/bin/lean checked
python3 recheck.py /path/to/lean-4.33.1-linux/bin/lean rebuilt --rebuild-imports
```

The second command builds each imported module from source in dependency order before compiling the three exported results.
