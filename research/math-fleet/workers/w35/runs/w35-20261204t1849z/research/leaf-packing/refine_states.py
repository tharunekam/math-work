"""Check whether capped parent searches explain the remaining numerical gap.

This recomputes only the saved representative states; it does not grow a
new tree or assert a formal result. Output stays compact.
"""
from pathlib import Path
import importlib.util
import json
import time

HERE = Path(__file__).parent
spec = importlib.util.spec_from_file_location("packing", HERE / "explore.py")
e = importlib.util.module_from_spec(spec)
spec.loader.exec_module(e)
e.d.ROOTS = frozenset((313,))
e.d.closure = e.closure
e.EXTENDED_MERSENNE = True
states = json.loads((HERE / "tree-advanced.json.summary.json").read_text())["first_unresolved"]
out = {"discovery_only": True, "source": "tree-advanced.json.summary.json", "results": []}
for state in states[:5]:
    for precision in (1024, 4096, 16384):
        started = time.monotonic()
        lo, up, details = e.bounds(frozenset(state["I"]), state["threshold"], 128, True, True, precision)
        row = {"index": state["index"], "search_k": precision,
               "upper": str(up), "upper_float": float(up), "closed": up < 2,
               "seconds": round(time.monotonic()-started, 3),
               "unknown_parent_bounds": {p: w["minimum"] for p, w in details["beta_proof"].items()
                 if w["kind"] == "unknown_parent_lower_bound"}}
        out["results"].append(row)
        (HERE / "refined-states.json").write_text(json.dumps(out, indent=2)+"\n")
        print(json.dumps(row), flush=True)
        if up < 2:
            break
