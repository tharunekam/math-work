"""Exercise the formerly failing open-search response with a closed first-party PR."""
import importlib.util
from pathlib import Path
import re
import sys
from types import SimpleNamespace

spec = importlib.util.spec_from_file_location("continuation", sys.argv[1])
index = importlib.util.module_from_spec(spec)
spec.loader.exec_module(index)
repo = "lefttosolve2/open-math-agents"
def node(number, state):
    return {"number": number, "state": state, "title": "[batch] proof", "baseRefName": "main", "repository": {"nameWithOwner": repo}}
result = {"issueCount": 2, "nodes": [node(10, "OPEN"), node(11, "CLOSED")],
          "pageInfo": {"hasNextPage": False, "endCursor": None}}
calls = []
def direct(path):
    calls.append(path)
    return {"number": 11, "state": "closed", "base": {"ref": "main", "repo":{"full_name": repo}}}
oma = SimpleNamespace(UPSTREAM=repo, BATCH_SEARCH="changedFiles", publisher_graphql=lambda *a, **k: {"search": result}, gh_json=direct)
audit = SimpleNamespace(oma=oma, BATCH_TITLE=re.compile(r"^\[batch\]"), version=lambda row: None, stamp=lambda: "test")
budget = SimpleNamespace(check=lambda: None)
rows, excluded = index.read_window(audit, 0, 10, budget)
assert list(rows) == [10] and excluded[0]["pr"] == 11 and calls == ["repos/" + repo + "/pulls/11"]
oma.gh_json = lambda _: {"number": 11, "state": "open", "base": {"ref":"main","repo":{"full_name":repo}}}
try:
    index.read_window(audit, 0, 10, budget)
except ValueError as exc:
    assert "unconfirmed change" in str(exc)
else:
    raise AssertionError("disagreed live membership was incorrectly cleared")
print("Partitioned membership and independent closed-PR readback tests passed.")
