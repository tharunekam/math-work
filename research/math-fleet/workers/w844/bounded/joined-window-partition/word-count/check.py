"""Verify the exact three word-popcount children in the original W844 stock sandbox."""
import hashlib
import importlib.util
import json
import os
import sys
from pathlib import Path

folder = Path(__file__).resolve().parent
worker = folder.parents[2]
spec = importlib.util.spec_from_file_location("w844_bounded_check", worker / "bounded/check.py")
checker = importlib.util.module_from_spec(spec)
spec.loader.exec_module(checker)
manifest = json.loads((folder / "manifest.json").read_text(encoding="utf-8"))
proof = os.environ["PROOF"]
candidates = {row["piece"]: row for row in manifest["candidates"]}
record = candidates[checker.SUBDIVISION]
if record["target"] != proof or checker.SUBDIVISION not in (1, 3, 4):
    raise ValueError("the workflow and chosen word-count target disagree")
data = (folder / proof).read_bytes()
if len(data) != record["bytes"] or hashlib.sha256(data).hexdigest() != record["sha256"]:
    raise ValueError("word-count source digest mismatch")
original_selection = checker.selected_sources

def sources(workspace):
    rows = original_selection(workspace)
    reduction = manifest["canonical_reduction"]
    if rows[-1][2] != proof or rows[-2][2] != reduction["path"]:
        raise ValueError("stock source and parent selection disagree")
    if checker.EXPECTED_BLOBS[reduction["path"]] != reduction["blob"]:
        raise ValueError("the checked split prerequisite changed")
    rows[-1] = (rows[-1][0], "bounded/joined-window-partition/word-count", proof)
    return rows

checker.selected_sources = sources
checker.EXPECTED_BLOBS[proof] = record["blob"]
phase, directory = sys.argv[1:]
phases = {
    "stage": checker.stage,
    "check": checker.check,
    "save": checker.save,
    "precheck": lambda workspace: checker.save(workspace, "precheck"),
}
phases[phase](Path(directory).resolve())
