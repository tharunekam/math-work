"""Retire exact queued predecessors of the repaired W402 proof checks."""
import json
from pathlib import Path
import cancel_superseded_checks as retire

worker = Path(__file__).resolve().parent.parent
plan = json.loads((worker/"checker/superseded-sources.json").read_bytes())
path = "research/math-fleet/workers/w402/edge-minimal/EdgeMinimal.lean"
expected = plan["original_edge_diagnostic"]["blob"]
seen = {}
for row in plan["candidates"]:
    if row["id"] == row["replacement"] or not row["path"].startswith(".github/workflows/w402-"):
        raise ValueError("invalid worker run identity")
    if row.get("source_path"):
        if row["source_path"] != path or row["old_blob"] != expected:
            raise ValueError("the original failure has a different source")
        for revision, digest in [(row["head"],row["old_blob"]), (row["replacement_head"],row["replacement_blob"])]:
            if revision not in seen:
                seen[revision] = retire.api("contents/"+path+"?ref="+revision)["sha"]
            if seen[revision] != digest:
                raise ValueError("immutable edge-minimality source has changed")
    elif not row.get("require_success") or row["replacement"] != plan["explicit_accepted_run"]:
        raise ValueError("a repeated explicit check must have its original success")
retire.SPECIFICATIONS = plan["candidates"]
retire.main()
record = json.loads(Path("replay/receipts/superseded-checks.json").read_bytes())
if len(record) != len(plan["candidates"]) or any("error" in row for row in record):
    raise ValueError("one or more queue observations failed")
