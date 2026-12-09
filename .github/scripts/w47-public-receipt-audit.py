from datetime import datetime, timezone
from hashlib import sha1, sha256
from pathlib import Path
from urllib.error import HTTPError, URLError
from urllib.parse import urlencode
from urllib.request import Request, urlopen
import gzip
import json
import os
import re
import sys
import time

ORIGIN = "https://lefttosolve.com"
REGISTRY = {"ref":"8fea828753a51440c1e10add99488990db73eb1a","path":"verification/oma-publication/ready.json","blob":"7b6d7e1f91b4c2797b64ae2a59861ebbf9fb4627","sha256":"2e9afdfe0a3d4be17445e0e9fb6487108e2a5502680dbd764cfea244a1617db6","bytes":242779}
FOCUS = {"w843":["proofs/Erdos687.erdos_687.parts.iii.R3.H1.R1.H1.R2.H1.lean","proofs/Erdos687.erdos_687.parts.iii.R3.H1.R1.H1.R2.H2.lean","proofs/Erdos687.erdos_687.parts.iii.R3.H1.R1.H1.R2.H3.lean","proofs/Erdos687.erdos_687.parts.iii.R3.H1.R1.H1.R2.H4.lean"],"w854":["reductions/OeisA247824.conjecture_2.R2.H2.R1.H1.R2.H2.R1.lean","proofs/OeisA247824.conjecture_2.R2.H2.R1.H1.R2.H2.R1.H1.lean","proofs/OeisA247824.conjecture_2.R2.H2.R1.H1.R2.H2.R1.H2.lean"],"e19":["reductions/Erdos19.erdos_19.R1.H1.R1.H1.R1.H3.R1.H1.R1.H4.R1.H4.R1.lean","proofs/Erdos19.erdos_19.R1.H1.R1.H1.R1.H3.R1.H1.R1.H4.R1.H4.R1.H1.lean"],"w843_parent":["reductions/Erdos687.erdos_687.parts.iii.R3.H1.R1.H1.R2.lean"]}
ROOT = Path("ledger-work")
EVIDENCE = ROOT / "evidence"
RAW = ROOT / "public-http"
EVIDENCE.mkdir(parents=True, exist_ok=True)
RAW.mkdir(parents=True, exist_ok=True)
last_request = 0.0
hex64 = re.compile("[0-9a-f]{64}")


def now():
    return datetime.now(timezone.utc).isoformat()


def write_json(path, obj):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(obj, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")


def load_json(path):
    return json.loads(path.read_bytes())


def get(endpoint):
    global last_request
    for attempt in range(4):
        time.sleep(max(0, 3.0 - (time.monotonic() - last_request)))
        req = Request(ORIGIN + endpoint, headers={"Accept": "application/json", "User-Agent": "OMA public receipt-chain mirror and registered-path reconciliation"})
        last_request = time.monotonic()
        try:
            with urlopen(req, timeout=40) as response:
                data = response.read()
                assert response.status == 200
                return data, response.headers.get("Date")
        except (HTTPError, URLError, TimeoutError) as error:
            if attempt == 3 or isinstance(error, HTTPError) and error.code not in (429, 500, 502, 503, 504):
                raise
            retry = error.headers.get("Retry-After", "") if isinstance(error, HTTPError) else ""
            time.sleep(max(int(retry) if retry.isdigit() else 0, 5*(attempt+1)))


def input_rows():
    source = Path("registry") / REGISTRY["path"]
    data = source.read_bytes()
    assert sha256(data).hexdigest() == REGISTRY["sha256"]
    assert sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest() == REGISTRY["blob"]
    rows = json.loads(data)["files"]
    result = {r["path"]: {"blob": r["blob"], "sha256": r["sha256"]} for r in rows}
    assert len(rows) == len(result) == 146
    return result


def live(paths, directory):
    result = []
    for offset in range(0, len(paths), 18):
        group = paths[offset:offset+18]
        shared = {"view": "earliest", "paths": ",".join(group)}
        results = {"paths": group, "observed_at": now()}
        for name, api, by in (("signed", "queue", None), ("pending_owner_excluded", "pending", "tharunekam"), ("pending_upstream_excluded", "pending", "lefttosolve2")):
            params = dict(shared)
            if by:
                params["by"] = by
            endpoint = "/api/" + api + "?" + urlencode(params)
            raw, date = get(endpoint)
            body = json.loads(raw)
            assert isinstance(body.get("earliest"), dict) and not (set(body["earliest"]) - set(group))
            assert body.get("live") is True if not by else bool(body.get("asOf"))
            file = directory / f"{offset:03d}-{name}.json"
            file.parent.mkdir(parents=True, exist_ok=True)
            file.write_bytes(raw)
            results[name] = {"endpoint": endpoint, "http_date": date, "sha256": sha256(raw).hexdigest(), "body": body}
        result.append(results)
    write_json(directory / "index.json", result)
    return result


def focus_live():
    paths = FOCUS["w843"] + FOCUS["e19"]
    records = live(paths, EVIDENCE / "priority-first")
    print("FIRST_OFFICIAL_FILING "+json.dumps(records, separators=(",", ":")), flush=True)


def full_chain():
    targets = input_rows()
    extras = {p for paths in FOCUS.values() for p in paths}
    matches = {p: [] for p in set(targets) | extras}
    pages, owner = [], []
    snapshot = None
    count = 0
    prior = "0" * 64
    portable = EVIDENCE / "complete-canonical-receipts.ndjson.gz"
    with portable.open("wb") as dst, gzip.GzipFile(fileobj=dst, mode="wb", filename="", mtime=0) as chain:
        while snapshot is None or count < snapshot["seq"]:
            start = count + 1
            initial_hash = prior
            endpoint = f"/api/receipts?after={count}&limit=1000"
            raw, date = get(endpoint)
            payload = json.loads(raw)
            if snapshot is None:
                snapshot = payload["head"]
                assert snapshot["seq"] >= 69480 and hex64.fullmatch(snapshot["hash"])
            assert payload["receipts"], (start, snapshot)
            filename = f"after-{count:08d}.json.gz"
            (RAW / filename).write_bytes(gzip.compress(raw, mtime=0))
            for row in payload["receipts"]:
                if count == snapshot["seq"]:
                    break
                line = row["line"]
                f = line.split(" ")
                digest = sha256(line.encode("utf-8")).hexdigest()
                seq = row["seq"]
                assert seq == count + 1 and len(f) == 10 and f[:2] == ["r1", str(seq)]
                assert re.fullmatch("[0-9a-f]{40}", f[5]) and bool(f[7])
                assert all(hex64.fullmatch(f[i]) for i in (6, 8, 9)) and f[9] == prior and row["entryHash"] == digest, seq
                chain.write(json.dumps({"seq": seq, "line": line, "entryHash": digest}, separators=(",", ":")).encode() + b"\n")
                count, prior = seq, digest
                item = {"seq": seq, "received_at": f[2], "handle": f[3], "path": f[4], "git_blob": f[5], "source_sha256": f[6],
                        "submission": f[7], "signature_sha256": f[8], "previous_hash": f[9], "entry_hash": digest}
                if f[3].lower() == "tharunekam":
                    owner.append(item)
                if f[4] in matches:
                    original = targets.get(f[4])
                    if original:
                        item = dict(item, exact_registered_source=(f[5], f[6]) == (original["blob"], original["sha256"]))
                    matches[f[4]].append(item)
            pages.append({"endpoint": endpoint, "compressed_response": filename, "http_sha256": sha256(raw).hexdigest(), "http_date": date,
                          "first": start, "last": count, "hash_before_page": initial_hash, "last_verified_hash": prior, "server_head": payload["head"]})
            if len(pages) % 10 == 0:
                print(f"Validated signed receipt {count} of frozen head {snapshot['seq']}", flush=True)
    assert count == snapshot["seq"] and prior == snapshot["hash"]
    controls = {58356: FOCUS["w843_parent"][0], 69478: FOCUS["w854"][1], 69479: FOCUS["w854"][2], 69480: FOCUS["w854"][0]}
    assert {r["seq"]: p for p in matches for r in matches[p] if r["seq"] in controls} == controls
    registered = {p: {"registered_source": targets[p], "receipts": matches[p]} for p in targets}
    write_json(EVIDENCE / "registered-146-by-path.json", registered)
    write_json(EVIDENCE / "focused-history.json", {group: {p: matches[p] for p in paths} for group, paths in FOCUS.items()})
    write_json(EVIDENCE / "all-tharunekam-receipts.json", owner)
    write_json(EVIDENCE / "verified-pages.json", pages)
    summary = {"observed_at": now(), "head": snapshot, "validated_receipts": count, "pages": len(pages),
               "portable_receipt_log_sha256": sha256(portable.read_bytes()).hexdigest(),
               "portable_receipt_log_bytes": portable.stat().st_size, "registry": REGISTRY, "registered_paths": len(registered),
               "registered_paths_with_any_receipt": sum(bool(r["receipts"]) for r in registered.values()),
               "registered_paths_with_exact_tharunekam_receipt": sum(any(v["handle"].lower()=="tharunekam" and v["exact_registered_source"] for v in r["receipts"]) for r in registered.values()),
               "owner_receipts": len(owner), "positive_control_sequences": sorted(controls)}
    write_json(EVIDENCE / "summary.json", summary)
    print("FULL_FILING_CHAIN "+json.dumps(summary, separators=(",", ":")), flush=True)


def current_filing():
    rows = input_rows()
    records = live(list(rows), EVIDENCE / "priority-146")
    aggregate = {name: {} for name in ("signed", "pending_owner_excluded", "pending_upstream_excluded")}
    for group in records:
        for key in aggregate:
            aggregate[key].update(group[key]["body"]["earliest"])
    write_json(EVIDENCE / "current-146.json", {"observed_at": now(), **aggregate})
    print("REGISTRY_LIVE_COUNTS "+json.dumps({k:len(m) for k,m in aggregate.items()}), flush=True)


def states():
    focus = load_json(EVIDENCE / "focused-history.json")
    registered = load_json(EVIDENCE / "registered-146-by-path.json")
    previous = EVIDENCE / "focused-states.json"
    readings = load_json(previous) if sys.argv[1] == "states" and previous.exists() else {}
    accepted = set(map(int, readings))
    def record(row):
        seq = row["seq"]
        if seq in accepted:
            return
        raw, date = get(f"/r/{seq}")
        obj = json.loads(raw)
        assert obj["seq"] == seq and obj["path"] == row["path"] and obj["handle"] == row["handle"]
        assert obj["entryHash"] == row["entry_hash"] == sha256(obj["line"].encode()).hexdigest()
        assert obj["line"].split()[5:7] == [row["git_blob"], row["source_sha256"]]
        accepted.add(seq)
        file = EVIDENCE / "receipt-states" / f"{seq}.json"
        file.parent.mkdir(parents=True, exist_ok=True)
        file.write_bytes(raw)
        readings[str(seq)] = {"path":obj["path"], "handle":obj["handle"], "state":obj.get("state"),
                               "landed":obj.get("landed"), "reason":obj.get("reason"), "server_date":date}
        if row["path"] in {p for paths in FOCUS.values() for p in paths}:
            print("FOCUSED_RECEIPT "+json.dumps(obj, separators=(",", ":")), flush=True)
    for group in ("w843", "e19", "w843_parent", "w854"):
        for rs in focus[group].values():
            for row in rs:
                record(row)
    write_json(EVIDENCE / "focused-states.json", readings)
    if sys.argv[1] == "focus-states":
        return
    for group in registered.values():
        for row in group["receipts"]:
            if row["handle"].lower() == "tharunekam" and row["exact_registered_source"]:
                record(row)
    write_json(EVIDENCE / "exact-author-states.json", readings)
    print(f"Captured {len(readings)} original or focused first-party dispositions", flush=True)


if __name__ == "__main__":
    actions = {"focus": focus_live, "chain": full_chain, "live": current_filing, "focus-states": states, "states": states}
    actions[sys.argv[1]]()
