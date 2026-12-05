"""Bind exact input files to every matching signed receipt through a fixed public ledger head."""
import argparse
import hashlib
import json
import time
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone
from pathlib import Path
from urllib.parse import urlencode
from urllib.request import Request, urlopen


def get_page(after, limit):
    for attempt in range(4):
        url = "https://lefttosolve.com/api/receipts?" + urlencode(
            {"after": after, "limit": limit, "t": int(time.time())})
        try:
            with urlopen(Request(url, headers={"User-Agent": "Open-Math-Research"}), timeout=35) as rt:
                return json.load(rt)
        except (ValueError, OSError):
            if attempt == 3:
                raise
            time.sleep(2**attempt)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--bindings", type=Path, nargs="+", required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    candidates = {}
    for path in args.bindings:
        packet = json.loads(path.read_bytes())
        rows = packet.get("rows", packet.get("sources")) if isinstance(packet, dict) else packet
        candidates.update({row["path"]: row for row in rows})
    head = get_page(0, 1)["head"]
    count = 0
    previous = "0" * 64
    matches = []
    with ThreadPoolExecutor(max_workers=3) as pool:
        pages = pool.map(lambda i: get_page(i, 1000), range(0,head["seq"],1000))
        for page in pages:
            for entry in page["receipts"]:
                if count == head["seq"]:
                    break
                cols = entry["line"].split(" ")
                count += 1
                if entry["seq"] != count or int(cols[1]) != count or cols[-1] != previous:
                    raise ValueError("broken signed receipt sequence at " + str(count))
                previous = hashlib.sha256(entry["line"].encode()).hexdigest()
                if previous != entry["entryHash"]:
                    raise ValueError("mismatched signed receipt digest at " + str(count))
                received, handle, path, blob, sha256, submission = cols[2:8]
                if path in candidates:
                    c = candidates[path]
                    matches.append({"seq": count, "path": path, "handle": handle,
                                    "received": received, "submission": submission,
                                    "blob": blob, "sha256": sha256,
                                    "entry_sha256": previous,
                                    "matches_source": c["blob"] == blob and c["sha256"] == sha256})
    if count != head["seq"] or previous != head["hash"]:
        raise ValueError("cannot authenticate the entire advertised public ledger")
    report = {"as_of": datetime.now(timezone.utc).isoformat(), "head_seq": count,
              "head_sha256": previous, "checked_inputs": len(candidates), "matches": matches}
    args.output.write_text(json.dumps(report,indent=2)+"\n")
    print(count,len(matches),len({r["path"] for r in matches if r["matches_source"]}),flush=True)


if __name__ == "__main__":
    main()
