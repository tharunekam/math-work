"""Count a conservative column-independent lower bound from complete interior source lines."""
import json
import runpy
from pathlib import Path
from sys import argv
from zipfile import ZipFile

using = runpy.run_path(str(Path(__file__).with_name("prune_affine_source.py")))
with ZipFile(argv[1]) as receipt:
    graph, sources = using["extract"](receipt)
root = argv[2] if len(argv) > 2 else "ProfiniteDomain.profinite_completion_domain_transfer"
if root not in graph:
    raise ValueError("The selected root is absent from the native graph")
used, _ = using["reachable"](graph, [root])
intervals, unresolved = using["group_ranges"](graph, used)
per_module = {}
for module, source in sources.items():
    visible = set()
    for (start, _, end, _), names in intervals[module].items():
        if names & used:
            visible.update(range(start + 1, end))
    clean_lines = using["without_comments"](source).splitlines()
    size = sum(len("".join(clean_lines[i - 1].split()).encode()) for i in visible)
    per_module[module] = {"complete_interior_lines":len(visible), "nonlayout_bytes":size}
total = sum(x["nonlayout_bytes"] for x in per_module.values())
report = {"root":root,"reachable_constants":len(used),"unlocated_constants":len(unresolved),
          "complete_interior_source_line_bytes":total,"excess_over_standard_cap":total-524288,
          "modules":per_module}
print(json.dumps(report, indent=2, sort_keys=True))
