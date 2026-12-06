"""Read the live problem board and exact filing order before W390 publication."""
from datetime import datetime, timezone
import json
from hashlib import sha256
from urllib.parse import urlencode
from pathlib import Path
import re
import runpy
import sys

TARGET = "Erdos500.erdos_500.variants.turan_conjecture.R1.H2.R1.H2"
OBSERVER = "cleanup/w116-erdos107-publication/owner-f1ea29bd/observe-priority.py"
PUBLISHER = "tools/oma_publish.py"
FUNDED = "research/math-fleet/workers/w390/evidence/funded-open-paths-20261206T0747Z.json"


NEXT_ROOTS = ("wp-hodge-conjecture", "wpc-yang-mills-existence-and-mass-gap")
HODGE_SUPPORT = ("wp-hodge-conjecture.R2.H2", "wp-hodge-conjecture.R2.H2.R1.H1",
                 "wp-hodge-conjecture.R2.H2.R1.H2")
R49_PATH = "proofs/Erdos1052.erdos_1052.R49.H2.R1.H3.lean"
R49_SUBMISSIONS = (
    ("f33e8b473e6d4780e48d40d8", "tharunekam", "dde52d4ea49e4f04ac19d0a4d27755b90e56b9e9",
     "c49402d23892491bef5a4d1960701c65c7848e1a195ac7b9518367ad6deabb63"),
    ("b5c6e607cbfe55e453d0b73d", "Cameron-Lyons", "3aca2c41407c418682101be0be1ff638353659c2",
     "1b9ed25d245a573b9dfb44fe1557c27af205a13f6803f6365bdd96206c93bc00"),
)


def r49_receipt(request, submission, handle, blob, sha256):
    """Read the two published receipt URLs named in the W95/PR 207605 alert."""
    code, data = request("/api/submissions/" + submission)
    rows = data.get("receipts", [])
    matches = [r for r in rows if isinstance(r, dict) and r.get("path") == R49_PATH]
    result = {"http": code, "submission": submission, "expected_handle": handle,
              "expected_blob": blob, "expected_sha256": sha256,
              "response_id": data.get("id"), "response_handle": data.get("handle"),
              "response_state": data.get("state"), "matching_path_count": len(matches)}
    if len(matches) != 1:
        return {**result, "bound": False}
    row = matches[0]
    result["row"] = {k: row.get(k) for k in ("seq", "handle", "path", "receivedAt", "state",
                                            "entryHash", "submission", "gitBlob", "sha256")}
    timestamp = row.get("receivedAt")
    try:
        dated = datetime.fromisoformat(timestamp.replace("Z", "+00:00")).utcoffset() is not None
    except (AttributeError, TypeError, ValueError):
        dated = False
    result["bound"] = (code == 200 and data.get("id") == submission and data.get("handle") == handle
                       and row.get("submission") == submission and row.get("handle") == handle
                       and type(row.get("seq")) is int and row["seq"] > 0 and dated
                       and bool(re.fullmatch(r"[0-9a-f]{64}", str(row.get("entryHash", ""))))
                       and row.get("gitBlob") == blob and row.get("sha256") == sha256)
    return result


def signed_source(request, path):
    """Bind an exact signed occupancy to its public receipt, envelope and source hashes."""
    q = urlencode({"view": "earliest", "paths": path})
    http, index = request("/api/queue?" + q)
    if http != 200 or index.get("live") is not True or not isinstance(index.get("earliest"), dict):
        raise ValueError(f"Exact signed index unavailable: HTTP {http}")
    current = index["earliest"].get(path)
    if current is None:
        return {"status": "no_current_earliest", "path": path, "index_http": http}
    seq = current.get("seq") if isinstance(current, dict) else current
    if type(seq) is not int or seq < 1:
        raise ValueError(f"Exact signed index has no integer sequence: {current!r}")
    return source_at_sequence(request, path, seq)


def source_at_sequence(request, path, seq):
    """Follow a filed receipt even after it leaves the pending index."""
    rc, detail = request(f"/r/{seq}")
    lc, ledger = request("/api/receipts?" + urlencode({"after": seq - 1, "limit": 1}))
    rows = ledger.get("receipts", [])
    if rc != 200 or lc != 200 or len(rows) != 1 or detail.get("seq") != seq or rows[0].get("seq") != seq:
        raise ValueError(f"Receipt {seq} or ledger unavailable: {rc}/{lc}")
    L = detail.get("line", "")
    fields = L.split(" ")
    digest = sha256(L.encode("utf-8")).hexdigest()
    if (len(fields) != 10 or fields[:2] != ["r1", str(seq)] or fields[4] != path
            or detail.get("path") != path or detail.get("handle") != fields[3]
            or detail.get("receivedAt") != fields[2] or rows[0].get("line") != L
            or rows[0].get("entryHash") != digest or detail.get("entryHash") != digest
            or not re.fullmatch(r"[0-9a-f]{24}", fields[7])
            or detail.get("submission") != "/api/submissions/" + fields[7]):
        raise ValueError(f"Inconsistent immutable receipt at sequence {seq}")
    code, envelope = request("/api/submissions/" + fields[7])
    signed = [r for r in envelope.get("receipts", []) if r.get("seq") == seq and r.get("path") == path]
    expected = {"seq": seq, "receivedAt": fields[2], "handle": fields[3], "path": path,
                "gitBlob": fields[5], "sha256": fields[6], "submission": fields[7], "entryHash": digest}
    if (code != 200 or envelope.get("id") != fields[7] or envelope.get("handle") != fields[3]
            or len(signed) != 1 or any(signed[0].get(k) != v for k, v in expected.items())):
        raise ValueError(f"Receipt {seq} and its public submission disagree")
    return {"status": "bound", **expected, "line": L, "source_record": signed[0],
            "receipt_state": detail.get("state"), "landed": detail.get("landed"),
            "rejection_reason": detail.get("reason"), "submission_state": envelope.get("state"),
            "receipt_url": f"https://lefttosolve.com/r/{seq}"}


def main():
    observer = runpy.run_path(OBSERVER)
    publisher = runpy.run_path(PUBLISHER)
    packet = json.loads(Path(FUNDED).read_text(encoding="utf-8"))
    roots = {r["id"] for r in packet["rows"]}
    if len(roots) != packet["counts"]["forms"] or TARGET in roots:
        raise ValueError("Unexpected funded-form input")
    paths = {f"proofs/{problem}.lean" for problem in roots | {TARGET} | set(NEXT_ROOTS) | set(HODGE_SUPPORT)}
    result = observer["collect"](publisher, paths)
    # The common observer uses the original worker's name for the hits field.
    for key in ("signed_priority", "legacy_pr_priority"):
        row = result[key]
        if "w116_hits" in row:
            row["hits"] = row.pop("w116_hits")
    request = publisher["site_request"]
    code, target = request("/api/problems/" + TARGET)
    target_ok = (code == 200 and target.get("kind") == "step"
                 and target.get("proofFile") == f"proofs/{TARGET}.lean"
                 and "solution" in target and type(target.get("liveAgents")) is int)
    result["target"] = {"http": code, "response": target, "valid": target_ok}
    board_code, board = request("/api/problems?sort=prize&unsolved=1&limit=100")
    items = board.get("items")
    board_ok = (board_code == 200 and type(board.get("total")) is int and isinstance(items, list)
                and bool(items) and all(isinstance(r, dict) and isinstance(r.get("id"), str)
                and type(r.get("liveAgents")) is int and type(r.get("solved")) is bool for r in items))
    result["board"] = {"http": board_code, "valid": board_ok, "total": board.get("total"),
                       "upstream": board.get("upstream"), "items": items if board_ok else [],
                       "scope": "First page of the live prize-sorted unsolved index."}
    signed, legacy = result["signed_priority"], result["legacy_pr_priority"]
    target_path = f"proofs/{TARGET}.lean"
    result["exact_target"] = {}
    for label, row in (("signed", signed), ("legacy", legacy)):
        hits = row.get("hits", {})
        if row.get("control_passed") is not True:
            value = "unresolved"
        elif target_path in hits:
            value = "occupied"
        else:
            value = "clear"
        result["exact_target"][label] = value
    result["next_cash_roots"] = {}
    result["hodge_support_steps"] = {}
    for problem in NEXT_ROOTS + HODGE_SUPPORT:
        path = f"proofs/{problem}.lean"
        code, current = request("/api/problems/" + problem)
        valid = (code == 200 and current.get("proofFile") == path and "solution" in current
                 and type(current.get("liveAgents")) is int)
        output_rows = result["hodge_support_steps"] if problem in HODGE_SUPPORT else result["next_cash_roots"]
        if problem in HODGE_SUPPORT:
            valid = valid and current.get("kind") == "step"
        output_rows[problem] = {
            "http": code, "bound": valid, "proofFile": current.get("proofFile"),
            "kind": current.get("kind"), "legacy_pr": legacy.get("hits", {}).get(path),
            "solution": current.get("solution"), "liveAgents": current.get("liveAgents"),
            "signed": ("unresolved" if signed.get("control_passed") is not True else
                       "occupied" if path in signed.get("hits", []) else "clear"),
            "legacy": ("unresolved" if legacy.get("control_passed") is not True else
                       "occupied" if path in legacy.get("hits", {}) else "clear"),
        }
    # A prior fleet proof and a competing PR cite two public submissions.
    # Record each endpoint's own author, source and time. Their result is
    # independent of the publication check for the registered W390 proof.
    result["earlier_fleet_r49"] = [
        observer["observe"](lambda item=item: r49_receipt(request, *item))
        for item in R49_SUBMISSIONS
    ]
    result["w390_signed_source"] = observer["observe"](lambda: signed_source(request, target_path))
    result["tracked_receipt_51395"] = observer["observe"](lambda: source_at_sequence(request, target_path, 51395))
    binding = result["w390_signed_source"]
    if binding.get("status") == "bound":
        binding["matches_verified_fork"] = (binding["handle"] == "tharunekam"
            and binding["gitBlob"] == "f0a656fca1fac385d3a55379097b06f532c0a804"
            and binding["sha256"] == "e2d2bf8bf849dbaef0bbb7febb850a2b3026b0fe854528ca0a7cfbc1c0d02120")
    result["finished_at"] = datetime.now(timezone.utc).isoformat()
    result["legacy_scope"] = "Site pending index, using the publisher's include_owner=True. Inspect previously unindexed PR heads separately."
    output = Path(sys.argv[1])
    output.mkdir(parents=True, exist_ok=True)
    (output / "live-site.json").write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    summary = {"exact_target": result["exact_target"], "site_target": target_ok, "board": board_ok,
               "live_agents": target.get("liveAgents"), "target_solution": target.get("solution"),
               "observed": result["finished_at"], "board_rows": len(items) if board_ok else None,
               "signed": signed, "legacy": legacy, "signed_control": result["w251"]}
    print("W390_LIVE_FILING_ORDER " + json.dumps(summary, separators=(",", ":")))
    print("W390_CASH_ROOT_STATUS " + json.dumps(result["next_cash_roots"], separators=(",", ":")))
    print("W863_HODGE_SUPPORT_STEPS " + json.dumps(result["hodge_support_steps"], separators=(",", ":")))
    print("W390_TRACKED_RECEIPT_51395 " + json.dumps(result["tracked_receipt_51395"], separators=(",", ":")))
    print("W390_R49_SOURCE_MATCH " + json.dumps(result["earlier_fleet_r49"], separators=(",", ":")))
    print("W390_EXACT_SIGNED_SOURCE " + json.dumps(binding, separators=(",", ":")), flush=True)
    return (target_ok and board_ok and "unresolved" not in result["exact_target"].values()
            and binding.get("status") in ("bound", "no_current_earliest")
            and result["tracked_receipt_51395"].get("status") == "bound"
            and all(row["bound"] and "unresolved" not in (row["signed"], row["legacy"])
                    for row in result["hodge_support_steps"].values()))


if __name__ == "__main__":
    raise SystemExit(0 if main() else 2)
