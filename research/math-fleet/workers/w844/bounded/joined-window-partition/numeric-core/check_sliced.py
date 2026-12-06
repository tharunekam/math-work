"""Stage the sixteen-prime-group replacement through the original bounded checker."""
from pathlib import Path
import importlib.util
import hashlib
import json
import os
import sys

here = Path(__file__).resolve().parent
proof = os.environ["PROOF"]
worker = here.parents[2]
bound = worker / "bounded/check.py"
spec = importlib.util.spec_from_file_location("w844_bounded_check",bound)
checker = importlib.util.module_from_spec(spec)
spec.loader.exec_module(checker)
original_selection = checker.selected_sources
record = json.loads((here / "measured-input.json").read_text())
if proof != record["target"] or checker.SUBDIVISION != 2:
    raise ValueError("wrong bounded target")

def selection(workspace):
    rows = original_selection(workspace)
    if rows[-1][2] != proof:
        raise ValueError("original checker selected a different target")
    rows[-1] = (rows[-1][0],"bounded/joined-window-partition/numeric-core",proof)
    return rows

checker.selected_sources = selection
checker.EXPECTED_BLOBS[proof] = record["git_blob"]
phase, root = sys.argv[1:]
phases = {"stage":checker.stage,"check":checker.check,"save":checker.save,
          "precheck":lambda p:checker.save(p,"precheck")}
phases[phase](Path(root).resolve())
