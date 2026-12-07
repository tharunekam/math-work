"""Recover original checked sources and diagnostics from the already completed stock run."""
import base64
from datetime import datetime, timezone
import hashlib
import io
import json
import os
from pathlib import Path
import sys
import urllib.request
import zipfile

HERE = Path(__file__).resolve().parent
CONTRACT = json.loads((HERE / "geometry3-recovery.json").read_bytes())
OUT = Path(sys.argv[1]).resolve()
OUT.mkdir(parents=True, exist_ok=True)


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def save(relative, raw):
    path = OUT / relative
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(raw)


def emit(kind, path, raw):
    print(kind + " " + json.dumps({
        "path": path,
        "bytes": len(raw),
        "sha256": digest(raw),
        "base64": base64.b64encode(raw).decode("ascii"),
    }), flush=True)


def main():
    token = os.environ["GITHUB_TOKEN"]
    url = ("https://api.github.com/repos/" + CONTRACT["repository"]
           + "/actions/artifacts/" + str(CONTRACT["artifact"]) + "/zip")
    request = urllib.request.Request(url, headers={
        "Accept": "application/vnd.github+json",
        "Authorization": "Bearer " + token,
        "User-Agent": "math-fleet-w402-original-recovery",
    })
    with urllib.request.urlopen(request, timeout=60) as response:
        raw = response.read()
    if len(raw) != CONTRACT["bytes"] or digest(raw) != CONTRACT["sha256"]:
        raise ValueError("original archive digest differs")
    save("original.zip", raw)
    archive = zipfile.ZipFile(io.BytesIO(raw))
    if archive.testzip() is not None:
        raise ValueError("original archive CRC failure")
    inventory = [{"name": member.filename, "bytes": member.file_size, "crc": member.CRC}
                 for member in archive.infolist()]
    save("inventory.json", (json.dumps(inventory, indent=2) + "\n").encode())
    recovered = []
    for row in CONTRACT["files"]:
        path = row["path"]
        verdict_name = "result/" + Path(path).stem + "-verdict.json"
        receipt = archive.read(verdict_name)
        verdict = json.loads(receipt)
        if (digest(receipt) != row["receipt_sha256"]
                or verdict["file"] != path or verdict["verdict"] != row["verdict"]):
            raise ValueError("original verdict differs for " + path)
        save(verdict_name, receipt)
        if row["verdict"] == "accepted":
            source = archive.read("packet/files/" + path)
            expected = row["source"]
            blob = hashlib.sha1(b"blob " + str(len(source)).encode() + b"\0" + source).hexdigest()
            if (len(source) != expected["bytes"] or digest(source) != expected["sha256"]
                    or blob != expected["blob"]):
                raise ValueError("original checked source differs for " + path)
            save("sources/" + path, source)
            emit("W402_GEOMETRY3_SOURCE", path, source)
            emit("W402_GEOMETRY3_RECEIPT", path, receipt)
            recovered.append({"path": path, "blob": blob, "sha256": digest(source)})
    for member in archive.infolist():
        if not member.is_dir() and member.filename.startswith("result/"):
            body = archive.read(member.filename)
            save(member.filename, body)
            if member.filename.endswith((".log", ".stdout", ".stderr")) and len(body) <= 65536:
                emit("W402_GEOMETRY3_DIAGNOSTIC", member.filename, body)
    summary = {
        "observed_at": datetime.now(timezone.utc).isoformat(),
        "contract": CONTRACT,
        "all_crc_verified": True,
        "accepted_sources_recovered": recovered,
        "inventory": inventory,
    }
    save("recovery.json", (json.dumps(summary, indent=2) + "\n").encode())
    print("W402_GEOMETRY3_RECOVERY " + json.dumps(summary), flush=True)


if __name__ == "__main__":
    main()
