# Independent omission-pattern replay for the fifteen signed marks

All 217 omission patterns, checked separately, have no compatible exterior matching. Across the 16 inequivalent sections the matcher explored 45760 oriented roots, 22817333 nodes and 11451948 terminal subproblems. This supplements the whole-histogram exclusion in FIFTEEN-SIGNED-HISTOGRAM-EXCLUDED.md. The matching engine sees one omission pattern at a time; no elimination may depend upon sharing a branching decision between different omission patterns.

Run `python separate-affine-patterns.py` alongside the preceding source files. The JSON index identifies each canonical section, local pattern and omission list; the log records the complete finite search counters for that row.
