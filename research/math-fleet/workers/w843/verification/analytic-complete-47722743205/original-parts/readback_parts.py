"""Independently read every immutable archive part through public GitHub raw content."""
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone
from hashlib import sha1, sha256
from pathlib import Path
from urllib.request import Request, urlopen
import json

area = Path(__file__).resolve().parent
manifest = json.loads((area / "archive-parts/parts-manifest.json").read_bytes())
commit = "f65c5acb6a56b5877d6728432286a28ef4465cf7"
directory = "research/math-fleet/workers/w843/verification/analytic-complete-47722743205/original-parts/"
base = "https://raw.githubusercontent.com/tharunekam/math-work/" + commit + "/" + directory
request = Request(base + "parts-manifest.json", headers={"User-Agent": "W843 original archive verification"})
with urlopen(request, timeout=40) as response:
    raw_manifest = response.read()
assert json.loads(raw_manifest) == manifest


def check(part):
    url = base + part["path"]
    digest = sha256()
    git_digest = sha1(b"blob " + str(part["bytes"]).encode() + b"\0")
    count = 0
    with urlopen(Request(url, headers={"User-Agent": "W843 original archive verification"}),
                 timeout=40) as response:
        assert response.status == 200
        while data := response.read(65536):
            digest.update(data)
            git_digest.update(data)
            count += len(data)
    assert count == part["bytes"] and digest.hexdigest() == part["sha256"]
    assert git_digest.hexdigest() == part["git_blob"]
    return {"path": part["path"], "url": url, "bytes": count,
            "sha256": digest.hexdigest(), "git_blob": git_digest.hexdigest(),
            "observed_utc": datetime.now(timezone.utc).isoformat()}


verified = []
with ThreadPoolExecutor(max_workers=3) as pool:
    for result in pool.map(check, manifest["parts"]):
        verified.append(result)
        (area / "archive-parts/readback-progress.json").write_text(json.dumps(verified, indent=2) + "\n")
        print("verified", len(verified), "of", len(manifest["parts"]), flush=True)
assert len(verified) == 30 and sum(row["bytes"] for row in verified) == manifest["original_bytes"]
receipt = {"commit": commit, "directory": directory, "parts": verified,
           "manifest_sha256": sha256(raw_manifest).hexdigest(),
           "original_zip_sha256": manifest["original_sha256"],
           "complete": True, "readback_route": "public immutable GitHub raw content"}
(area / "archive-parts/remote-readback.json").write_text(json.dumps(receipt, indent=2) + "\n")
print(json.dumps({"complete": True, "commit": commit, "parts": len(verified),
                  "bytes": sum(row["bytes"] for row in verified)}))
