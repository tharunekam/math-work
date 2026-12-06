"""Exercise the observed GraphQL file resolver response and false absence controls."""
import copy
import json
from pathlib import Path
import runpy
import sys

src = runpy.run_path(str(Path(sys.argv[1])))
read = src["response_data"]
path, control, page, fallback = (src[k] for k in ("PROOF", "CONTROL", "PAGE", "FALLBACK"))
base = "2f2c4a5502cbd25aada872017c5c5df2e709dc1a"
tip = "5340cab5edcc7912b0e2605c426536adf7966d24"
blob = "f0a656fca1fac385d3a55379097b06f532c0a804"
absent = {"oid": base, "candidate": None}
present = {"oid": tip, "candidate": {"oid": blob, "path": path, "mode": 33188}}
message = f"Could not resolve file for path '{path}'."
neg = ["upstream", "object", "candidate"]
one = ["repository", "pullRequests", "nodes", 0, "commits", "nodes", 0, "commit", "candidate"]
two = one.copy()
two[3] = 1
fb = ["repository", "object", "candidate"]
args = {"head": tip, "base": base, "path": path, "oid": base}
tests = []


def error(at, kind="NOT_FOUND", text=message):
    return {"type": kind, "path": at, "message": text}


def check(name, ok, doc, data, errors, variables=None):
    payload = {"data": copy.deepcopy(data)}
    if errors is not None:
        payload["errors"] = copy.deepcopy(errors)
    before = copy.deepcopy(payload)
    try:
        result = read(payload, doc, args if variables is None else variables)
    except (ValueError, KeyError, IndexError, TypeError, RuntimeError):
        if ok:
            raise
    else:
        if not ok or result != before["data"]:
            raise AssertionError(name)
    assert payload == before, name
    tests.append(name)


def controls(n=absent, p=present):
    return {"fork": {"object": p}, "upstream": {"object": n}}


def pr_page(*commits):
    return {"repository": {"pullRequests": {"nodes": [
        {"headRefOid": c["oid"], "commits": {"nodes": [{"commit": c}]}}
        for c in commits]}}}


check("clean response", True, control, controls(), None)
check("actual upstream absent and actual fork present", True, control, controls(), [error(neg)])
check("two independent missing lookups on page", True, page, pr_page(absent, absent), [error(one), error(two)])
check("null and positive in the same page", True, page, pr_page(absent, present), [error(one)])
check("direct immutable fallback", True, fallback, {"repository": {"object": absent}}, [error(fb)])
check("positive control cannot be swallowed", False, control, controls(), [error(["fork", "object", "candidate"])])
check("inaccessible commit", False, control, controls(), [error(neg[:-1])])
check("unexpected resolver type", False, control, controls(), [error(neg, "FORBIDDEN")])
check("unrelated file", False, control, controls(), [error(neg, text="Could not resolve file for path 'other'.")])
check("mixed privilege and absence", False, control, controls(), [error(neg), error(neg, "FORBIDDEN")])
check("absent commit", False, control, controls(None), [error(neg)])
check("missing candidate field", False, control, controls({"oid": base}), [error(neg)])
check("present contradicts resolver", False, control, controls(present), [error(neg)])
check("wrong pinned negative commit", False, control, controls({"oid": tip, "candidate": None}), [error(neg)])
check("wrong fallback commit", False, fallback, {"repository": {"object": absent}}, [error(fb)], {**args, "oid": tip})
check("unknown query", False, "other query", controls(), [error(neg)])
check("arbitrary input file", False, control, controls(), [error(neg)], {**args, "path": "other"})
for label, index in (("negative", -1), ("boolean", False), ("string", "0"), ("out of bounds", 5)):
    bad = one.copy()
    bad[3] = index
    check(label + " page index", False, page, pr_page(absent), [error(bad)])
check("wrong nested node alias", False, page, pr_page(absent), [error(one[:4] + ["object"] + one[5:])])
check("invalid hex object ID", False, page, pr_page({"oid": "x" * 40, "candidate": None}), [error(one)])
print(json.dumps({"status": "passed", "cases": tests, "count": len(tests)}))
