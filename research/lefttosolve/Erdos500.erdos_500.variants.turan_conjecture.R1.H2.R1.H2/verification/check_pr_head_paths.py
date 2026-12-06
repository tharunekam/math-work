"""Synthetic controls for W390 immutable-head lookups and terminal partial receipts."""
import argparse
from contextlib import redirect_stdout
import copy
import gzip
import hashlib
import io
import json
from pathlib import Path
import runpy
import sys
import tempfile
from unittest.mock import patch

src = runpy.run_path(str(Path(sys.argv[1])))
read, doc = src["response_data"], src["batch_query"]
path, control, page = (src[k] for k in ("PROOF", "CONTROL", "PAGE"))
base = "2f2c4a5502cbd25aada872017c5c5df2e709dc1a"
tip = "5340cab5edcc7912b0e2605c426536adf7966d24"
blob = "f0a656fca1fac385d3a55379097b06f532c0a804"
absent = {"oid": base, "candidate": None}
present = {"oid": tip, "candidate": {"oid": blob, "path": path, "mode": 33188}}
controls = {"fork": {"object": present}, "upstream": {"object": absent}}
batch = {"repository": {"h0": absent, "h1": present}}
target = {"path": path, "h0": base, "h1": tip}
pins = {"head": tip, "base": base, "path": path}
negative = ["upstream", "object", "candidate"]
slot = ["repository", "h0", "candidate"]
passed = []


def error(at, kind="NOT_FOUND", message=None):
    return {"type": kind, "path": at, "message": message or f"Could not resolve file for path '{path}'."}


def run(name, accepted, document, arguments, payload, message=None):
    frozen = copy.deepcopy(payload)
    try:
        actual = read(payload, document, arguments)
    except (KeyError, ValueError, TypeError, RuntimeError) as exc:
        assert not accepted, (name, exc)
        if message is not None:
            assert message in str(exc), (name, exc)
    else:
        assert accepted and actual == frozen["data"], name
    assert frozen == payload, name
    passed.append(name)


run("metadata page", True, page, {}, {"data": {"repository": {"pullRequests": {}}}})
run("positive and negative immutable controls", True, control, pins, {"data": controls, "errors": [error(negative)]})
run("clean batch", True, doc(2), target, {"data": batch})
run("absent head with adjacent positive", True, doc(2), target, {"data": batch, "errors": [error(slot)]})
two = {"repository": {"h0": absent, "h1": {"oid": tip, "candidate": None}}}
run("two independently pinned empty fields", True, doc(2), target,
    {"data": two, "errors": [error(slot), error(["repository", "h1", "candidate"])]})
run("no GraphQL data retains error", False, page, {}, {"errors": [{"message": "schema failure"}]}, "schema failure")
run("null data retains error", False, control, pins, {"data": None, "errors": [{"message": "unavailable"}]}, "unavailable")
run("roster rejects partial errors", False, page, {}, {"data": {}, "errors": [error(slot)]})
run("changing exact proof path rejected", False, doc(2), {**target, "path": "another"}, {"data": batch})
run("unknown request rejected", False, "unknown", target, {"data": batch})
run("unknown alias without error rejected", False, doc(2), {"path": path, "h0": base, "h4": tip}, {"data": batch})
for name, location in (("object, not path", slot[:-1]), ("unqueried alias", ["repository", "h2", "candidate"]),
                       ("non-string alias", ["repository", 0, "candidate"]), ("wrong root", ["fork", "h0", "candidate"])):
    run(name, False, doc(2), target, {"data": batch, "errors": [error(location)]})
run("unrelated missing path", False, doc(2), target, {"data": batch, "errors": [error(slot, message="other file")]})
run("mixed field and access errors", False, doc(2), target, {"data": batch, "errors": [error(slot), error(slot, "FORBIDDEN")]})
run("absent object does not prove absent file", False, doc(2), target,
    {"data": {"repository": {"h0": None, "h1": present}}, "errors": [error(slot)]})
run("absent oid mismatch", False, doc(2), {**target, "h0": tip}, {"data": batch, "errors": [error(slot)]})
run("invalid hex oid", False, doc(2), {**target, "h0": "x" * 40},
    {"data": {"repository": {"h0": {"oid": "x" * 40, "candidate": None}}}, "errors": [error(slot)]})
run("missing candidate key", False, doc(2), target, {"data": {"repository": {"h0": {"oid": base}}}, "errors": [error(slot)]})
run("positive file contradicts NOT_FOUND", False, doc(2), target, {"data": batch, "errors": [error(["repository", "h1", "candidate"])]})
run("positive control cannot be null", False, control, pins, {"data": controls, "errors": [error(["fork", "object", "candidate"])]})
run("negative control exact oid required", False, control, {**pins, "base": tip}, {"data": controls, "errors": [error(negative)]})


def simulated(groups):
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        args = argparse.Namespace(head=tip, base=base, blob=blob, result=root)
        prs = [{"number": i + 1, "baseRefName": "main", "baseRefOid": base,
                "headRefOid": f"{1000+i:040x}", "state": "OPEN",
                "updatedAt": "2026-12-06T00:00:00Z", "mergedAt": None} for i in range(21)]
        calls = 0

        def request(document, variables):
            nonlocal calls
            if document == control:
                return controls
            if document == page:
                if groups == 0:
                    return read({"errors": [{"message": "roster unavailable"}]}, document, variables)
                return {"repository": {"pullRequests": {"nodes": prs, "pageInfo": {"hasNextPage": False}}}}
            if calls:
                return read({"errors": [{"message": "second batch unavailable"}]}, document, variables)
            calls += 1
            return {"repository": {key: {"oid": value, "candidate": present["candidate"] if key == "h0" else None}
                                   for key, value in variables.items() if key != "path"}}

        with patch.dict(src["check"].__globals__, {"query": request}), redirect_stdout(io.StringIO()):
            try:
                src["checked"](args)
            except RuntimeError as exc:
                assert "unavailable" in str(exc)
            else:
                raise AssertionError("partial scan reported completion")
        failure = json.loads((root / "failure.json").read_text())
        assert not failure["scan_complete"] and not (root / "report.json").exists()
        assert json.loads((root / "controls.json").read_text())["positive_control"]["candidate"]["oid"] == blob
        raw = gzip.decompress((root / "partial-heads.jsonl.gz").read_bytes()) if groups else b""
        assert failure["verified_partial_rows"] == failure["verified_partial_distinct_versions"] == len(raw.splitlines()) == 20 * groups
        assert failure["partial_rows_sha256"] == hashlib.sha256(raw).hexdigest()
        assert [r[6] for r in failure["hits_in_partial_rows"]] == ([blob] if groups else [])
        passed.append(f"retain controls and {20 * groups} checked rows after real failure")


simulated(0)
simulated(1)
print(json.dumps({"status": "passed", "cases": passed, "count": len(passed)}))
