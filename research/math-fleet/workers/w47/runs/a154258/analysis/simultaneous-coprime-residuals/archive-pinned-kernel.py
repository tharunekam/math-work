"""Validate the entire pinned build and archive its raw commands, dependency hashes, and stdout."""
import base64
import gzip
import hashlib
import json
import sys
from pathlib import Path


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main(build, target, final):
    recdir = build / "receipts"
    target.mkdir(exist_ok=True)
    todo = [final]
    records = {}
    while todo:
        unit = todo.pop()
        if unit in records:
            continue
        receipt = json.loads((recdir / (unit + ".json")).read_text())
        src = build / (unit + ".lean")
        obj = build / (unit + ".olean")
        assert receipt["exit"] == 0 and receipt["unit"] == unit
        assert obj.read_bytes()[:5] == b"olean" and obj.stat().st_size == receipt["bytes"]
        assert receipt["sourceSHA256"] == digest(src) and receipt["oleanSHA256"] == digest(obj)
        assert not any(t in receipt["stdout"] for t in ["error:", "warning:", "sorryAx"])
        for key, value in receipt["localImports"].items():
            assert value == digest(build / (key + ".olean"))
            todo.append(key)
        records[unit] = receipt
    ordered = [records[k] for k in sorted(records)]
    archive = []
    for i in range(0, len(ordered), 45):
        payload = (json.dumps(ordered[i:i+45], separators=(",", ":")) + "\n").encode()
        name = f"units-{i:03d}-{min(i+45,len(ordered))-1:03d}.json.gz"
        q = target / name
        q.write_bytes(gzip.compress(payload, compresslevel=9, mtime=0))
        archive.append({"file": name, "sha256": digest(q), "uncompressedSHA256": hashlib.sha256(payload).hexdigest(),
                        "count": len(ordered[i:i+45])})
    index = {"final": final, "unitCount":len(ordered),"archive":archive,"finalReceipt":records[final],
             "verification": "For the complete transitive closure, checked successful exit, exact corresponding local source and interface SHA-256, interface magic and byte count, every local import SHA-256, and compiler output. Gzip files retain every complete compiler command and stdout."}
    (target/"index.json").write_text(json.dumps(index,indent=2)+"\n")
    print(final,len(ordered),sum((target/r["file"]).stat().st_size for r in archive))


if __name__ == "__main__":
    main(Path(sys.argv[1]),Path(sys.argv[2]),sys.argv[3])
