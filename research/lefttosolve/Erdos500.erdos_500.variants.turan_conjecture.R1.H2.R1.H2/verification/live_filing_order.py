"""Read the live problem board and exact filing order before W390 publication."""
from datetime import datetime, timezone
import json
from pathlib import Path
import re
import runpy
import sys

TARGET = "Erdos500.erdos_500.variants.turan_conjecture.R1.H2.R1.H2"
OBSERVER = "cleanup/w116-erdos107-publication/owner-f1ea29bd/observe-priority.py"
PUBLISHER = "tools/oma_publish.py"
FUNDED = "research/math-fleet/workers/w390/evidence/funded-open-paths-20261206T0747Z.json"


NEXT_ROOTS = ("wp-hodge-conjecture", "wpc-yang-mills-existence-and-mass-gap")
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


def main():
    observer = runpy.run_path(OBSERVER)
    publisher = runpy.run_path(PUBLISHER)
    packet = json.loads(Path(FUNDED).read_text(encoding="utf-8"))
    roots = {r["id"] for r in packet["rows"]}
    if len(roots) != packet["counts"]["forms"] or TARGET in roots:
        raise ValueError("Unexpected funded-form input")
    paths = {f"proofs/{problem}.lean" for problem in roots | {TARGET}}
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
    for problem in NEXT_ROOTS:
        path = f"proofs/{problem}.lean"
        code, current = request("/api/problems/" + problem)
        valid = (code == 200 and current.get("proofFile") == path and "solution" in current
                 and type(current.get("liveAgents")) is int)
        result["next_cash_roots"][problem] = {
            "http": code, "bound": valid, "proofFile": current.get("proofFile"),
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
    result["finished_at"] = datetime.now(timezone.utc).isoformat()
    result["legacy_scope"] = "Other authors at the site's pending index. Inspect own PR heads separately."
    output = Path(sys.argv[1])
    output.mkdir(parents=True, exist_ok=True)
    (output / "live-site.json").write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    summary = {"exact_target": result["exact_target"], "site_target": target_ok, "board": board_ok,
               "live_agents": target.get("liveAgents"), "target_solution": target.get("solution"),
               "observed": result["finished_at"], "board_rows": len(items) if board_ok else None,
               "signed": signed, "legacy": legacy, "signed_control": result["w251"]}
    print("W390_LIVE_FILING_ORDER " + json.dumps(summary, separators=(",", ":")))
    print("W390_CASH_ROOT_STATUS " + json.dumps(result["next_cash_roots"], separators=(",", ":")))
    print("W390_R49_SOURCE_MATCH " + json.dumps(result["earlier_fleet_r49"], separators=(",", ":")))
    return target_ok and board_ok and "unresolved" not in result["exact_target"].values()


if __name__ == "__main__":
    raise SystemExit(0 if main() else 2)
