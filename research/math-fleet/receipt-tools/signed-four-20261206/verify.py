"""Read and verify original public receipts, public SSH keys and exact accepted sources."""

import base64
import hashlib
import json
from datetime import datetime, timezone
from pathlib import Path
import re
import subprocess
import sys
from urllib.error import HTTPError
from urllib.parse import urlencode
from urllib.request import Request, urlopen

SITE = "https://lefttosolve.com"
OWNER = "tharunekam"
OUT = Path("verified-public-receipts")
OUT.mkdir(exist_ok=True)
request = json.loads(Path(sys.argv[1]).read_bytes())
observations = []


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def read_public(name, url):
    started = datetime.now(timezone.utc).isoformat()
    request = Request(url, headers={"User-Agent": "math-work-public-receipt-audit/1.0"})
    try:
        opened = urlopen(request, timeout=25)
    except HTTPError as exc:
        opened = exc
    with opened as response:
        raw = response.read(4_000_001)
        assert len(raw) <= 4_000_000
        row = {"url": url, "name": name, "status": response.status, "bytes": len(raw),
               "sha256": digest(raw), "started_at": started,
               "finished_at": datetime.now(timezone.utc).isoformat()}
    observations.append(row)
    (OUT / name).write_bytes(raw)
    print("PUBLIC-RAW", name, json.dumps(row), base64.b64encode(raw).decode(), flush=True)
    return row["status"], raw


def get(name, url):
    status, raw = read_public(name, url)
    if status != 200:
        raise RuntimeError(f"{name} returned HTTP {status}")
    return raw


def git(*args):
    return subprocess.check_output(["git", *args])


def verify(row, earliest, signers):
    seq, file = row["seq"], row["file"]
    obj = request["accepted_source_commit"] + ":" + row["source"]
    source = git("show", obj)
    calculated = hashlib.sha1(f"blob {len(source)}\0".encode() + source).hexdigest()
    assert len(source) == row["bytes"] and digest(source) == row["sha256"]
    assert calculated == row["git_blob"] == git("rev-parse", obj).decode().strip()

    receipt = json.loads(get(f"receipt-{seq}.json", f"{SITE}/r/{seq}"))
    assert (receipt["seq"], receipt["handle"], receipt["path"]) == (seq, OWNER, file)
    submission = receipt["submission"]
    assert re.fullmatch(r"/api/submissions/[0-9a-f]+", submission)
    envelope = json.loads(get(f"submission-{seq}.json", SITE + submission))
    assert submission == "/api/submissions/" + envelope["id"] and envelope["handle"] == OWNER
    signed_rows = [v for v in envelope["receipts"] if v["seq"] == seq]
    assert len(signed_rows) == 1
    signed = signed_rows[0]
    for key in ("seq", "receivedAt", "handle", "path", "entryHash"):
        assert signed[key] == receipt[key], key
    assert signed["submission"] == envelope["id"]
    assert signed["gitBlob"] == calculated and signed["sha256"] == digest(source)
    fields = ["r1", str(seq), receipt["receivedAt"], OWNER, file, calculated, digest(source),
              envelope["id"], signed["sigDigest"], signed["prevHash"]]
    assert receipt["line"] == " ".join(fields)
    assert digest(receipt["line"].encode()) == receipt["entryHash"]

    manifest = envelope["manifest"].encode("utf-8")
    manifest_lines = envelope["manifest"].splitlines()
    assert manifest_lines[0] == "lefttosolve submission v1" and "handle " + OWNER in manifest_lines
    expected = " ".join(("file", file, calculated, digest(source)))
    assert [v for v in manifest_lines if v.startswith("file " + file + " ")] == [expected]
    armored = envelope["signature"]
    binary = base64.b64decode("".join(s for s in armored.splitlines() if not s.startswith("-----")),
                              validate=True)
    assert digest(binary) == signed["sigDigest"]
    signature = OUT / f"signature-{seq}.txt"
    signature.write_bytes(armored.encode())
    (OUT / f"manifest-{seq}.txt").write_bytes(manifest)
    process = subprocess.run(["ssh-keygen", "-Y", "verify", "-f", str(signers), "-I", OWNER,
                              "-n", "lefttosolve-submit", "-s", str(signature)],
                             input=manifest, capture_output=True, timeout=20)
    print("SSH-VERIFY", seq, process.returncode, process.stdout.decode(), process.stderr.decode(),
          flush=True)
    process.check_returncode()
    return {"seq": seq, "label": row["label"], "submission": envelope["id"], "path": file,
            "git_blob": calculated, "source_sha256": digest(source), "source_bytes": len(source),
            "signature_sha256": digest(binary), "received_at": receipt["receivedAt"],
            "receipt_state": receipt.get("state"), "envelope_file_state": signed.get("state"),
            "earliest_at_observation": earliest.get(file), "ssh_output": process.stdout.decode()}


keys = get("github-public-keys.txt", "https://github.com/tharunekam.keys")
key_lines = [v for v in keys.decode().splitlines() if v.strip()]
assert key_lines
signers = OUT / "allowed_signers"
signers.write_bytes("".join(OWNER + " " + v + "\n" for v in key_lines).encode())
paths = ",".join(row["file"] for row in request["rows"])
query = urlencode({"view": "earliest", "paths": paths})
results, failures, earliest = [], [], {}
try:
    all_author = json.loads(get("all-author-queue.json", SITE + "/api/queue?" + query))
    assert all_author.get("live") is True
    earliest = all_author["earliest"]
except Exception as exc:
    failures.append({"stage": "all-author-queue", "error": repr(exc)})

for row in request["rows"]:
    try:
        results.append(verify(row, earliest, signers))
    except Exception as exc:
        failures.append({"seq": row["seq"], "error": repr(exc)})
report = {"sources_commit": request["accepted_source_commit"], "observations": observations,
          "verified": results, "failures": failures}
(OUT / "audit.json").write_text(json.dumps(report, indent=2) + "\n")
print("PUBLIC-AUDIT", json.dumps(report), flush=True)
if failures:
    raise SystemExit(1)
