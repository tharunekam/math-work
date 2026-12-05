"""Observe W116 signed and legacy PR priority with two independent positive controls."""
import argparse
import datetime as dt
from hashlib import sha1
import json
from pathlib import Path
import runpy
from urllib.parse import urlencode

PUBLISHER = "633e7521ecf0ee13716a34a1adc7514afb6b119a"
READY = "687dc06358df0cc4a66f4a9c63c3f2cace654b54"
W251 = "proofs/Erdos500.erdos_500.variants.turan_conjecture.R1.H2.R1.H1.lean"
SID = "59eae2e4a402dd374da563a9"
ENTRY = "ef10de92035858d1485d3b7870a61fc61113246c957fd319a6a907b3c9f6f5ae"
BLOB = "6bcd377e52919d114d748e75b07268d7fc8c48fd"
SHA256 = "07459738c04cb71f2500af139f7ef940f3f1ec6acf4c69d26845725ab31da9f0"
PR_PATH = "proofs/Erdos1191.erdos_1191.parts.i.R2.H2.R2.H2.lean"


def pinned(path, oid):
    data = Path(path).read_bytes()
    if sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest() != oid:
        raise ValueError(f"Unexpected Git blob for {path}")
    return data


def inputs(publisher_file, packet_file):
    pinned(publisher_file, PUBLISHER)
    packet = json.loads(pinned(packet_file, READY))
    return runpy.run_path(str(publisher_file)), set(packet["exclusion_paths"])


def observe(fn):
    try:
        return fn()
    except Exception as exc:
        return {"status": "unavailable", "error": str(exc)}


def receipt(pub):
    code, env = pub["site_request"]("/api/submissions/" + SID)
    if code != 200 or (env.get("id"), env.get("handle")) != (SID, "tharunekam"):
        raise ValueError(f"W251 envelope identity or HTTP response differs ({code})")
    rows = [r for r in env["receipts"] if type(r.get("seq")) is int and r["seq"] == 43838 and r.get("path") == W251]
    if len(rows) != 1:
        raise ValueError("Missing or ambiguous W251 receipt")
    r = rows[0]
    expected = {"handle": "tharunekam", "submission": SID, "entryHash": ENTRY, "gitBlob": BLOB, "sha256": SHA256}
    if any(r.get(k) != v for k,v in expected.items()) or not isinstance(r.get("state"), str) or not r["state"]:
        raise ValueError("W251 ledger or source binding differs")
    return {"status": "verified", "receipt": 43838, "path": W251, "submission": SID,
            "state": r["state"], "submission_state": env.get("state"), "entry_hash": ENTRY,
            "source_blob": BLOB, "source_sha256": SHA256, "received_at": r.get("receivedAt")}


def status(hits, passed, control):
    return {"status": "occupied" if hits else ("complete_empty" if passed else "inconclusive_control"),
            "w116_hits": hits, "control_passed": passed, "control": control}


def signed(pub, paths, ledger):
    found = pub["site_earliest"](paths | {W251})
    # The production reader returns path occupancy. Bind that control to its exact receipt independently.
    probe = observe(lambda: pub["site_request"]("/api/queue?" + urlencode({"view":"earliest","paths":W251})))
    if isinstance(probe, dict):
        return status(sorted(paths & found), False, {"path_visible":W251 in found, "specific_index_error":probe})
    code, raw = probe
    row = raw.get("earliest", {}).get(W251) if isinstance(raw.get("earliest"), dict) else None
    usable = code == 200 and raw.get("live") is True and raw.get("enabled") is not False
    identity = None
    if type(row) is int:
        identity = row == 43838
    elif isinstance(row, dict):
        checks = []
        for key in ("seq", "receipt", "receiptSeq"):
            if key in row and (type(row[key]) is int or isinstance(row[key], str)):
                checks.append(row[key] in (43838, "43838", "/r/43838", "https://lefttosolve.com/r/43838", "https://www.lefttosolve.com/r/43838"))
        if "entryHash" in row:
            checks.append(row["entryHash"] == ENTRY)
        if "submission" in row:
            checks.append(row["submission"] in (SID, "/api/submissions/" + SID,
                          "https://lefttosolve.com/api/submissions/" + SID))
        if checks:
            identity = all(checks)
    passed = W251 in found and usable and identity is True and ledger["status"] == "verified"
    return status(sorted(paths & found), passed, {"path_visible": W251 in found, "receipt":43838,
                  "specific_index_http":code, "specific_index_row":row, "exact_index_identity":identity,
                  "verified_ledger":ledger["status"] == "verified"})


def pending(pub, paths):
    rows = pub["earlier_paths"](paths | {PR_PATH}, include_owner=True)
    pr = rows.get(PR_PATH)
    return status({k: rows[k] for k in sorted(paths & rows.keys())}, type(pr) is int and pr == 149983,
                  {"path": PR_PATH, "expected_pr": 149983, "observed_pr": pr})


def collect(pub, paths):
    now = lambda: dt.datetime.now(dt.timezone.utc).isoformat()
    result = {"started_at":now(), "exclusions":sorted(paths), "filing_authorized":False}
    result["w251"] = observe(lambda: receipt(pub))
    result["signed_priority"] = observe(lambda: signed(pub, paths, result["w251"]))
    result["legacy_pr_priority"] = observe(lambda: pending(pub, paths))
    result["finished_at"] = now()
    return result


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("publisher", type=Path)
    ap.add_argument("ready", type=Path)
    args = ap.parse_args()
    print(json.dumps(collect(*inputs(args.publisher, args.ready)), sort_keys=True, indent=2))
