"""Read and authenticate W406's existing signed finite-43 submission."""
import base64
import hashlib
import json
import os
from datetime import datetime, timezone
from pathlib import Path
import subprocess
import sys
import tempfile
from urllib.error import HTTPError
from urllib.request import Request, urlopen

SEQ = 50488
HANDLE = "tharunekam"
PATH = "reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1.lean"
BLOB = "a85f570615805b4f734d39b1c2969d3d8f81d114"
SHA256 = "543d1364b0a4daab0a494fbdac997ac45070211c92eb01c2adbbc0e1f04d5d25"
SITE = "https://www.lefttosolve.com"
GITHUB = "https://api.github.com/repos/lefttosolve2/open-math-agents"

def fetch(url):
    with urlopen(Request(url, headers={"User-Agent": "math-fleet-w406-receipt"}), timeout=40) as response:
        return response.read()

def get(url):
    return json.loads(fetch(url))

def digest(data):
    return hashlib.sha256(data).hexdigest()

def require(ok, message):
    if not ok:
        raise ValueError(message)

def ledger(seq):
    url = f"{SITE}/api/receipts?after={seq-1}&limit=1"
    body = get(url)
    if len(body["receipts"]) != 1:
        raise ValueError("expected a single ledger record")
    row = body["receipts"][0]
    require(row["seq"] == seq and digest(row["line"].encode()) == row["entryHash"], "invalid entry hash")
    return url, row

def main(output):
    url, row = ledger(SEQ)
    previous_url, previous = ledger(SEQ - 1)
    version, seq, received, handle, path, blob, sha, batch, sig_digest, previous_hash = row["line"].split(" ")
    require((version, seq, received, handle, path, blob, sha) ==
            ("r1", str(SEQ), "2026-12-06T11:55:45.059Z", HANDLE, PATH, BLOB, SHA256), "unexpected signed identity or bytes")
    require(previous_hash == previous["entryHash"], "previous receipt hash disagrees")
    endpoint = SITE + "/api/submissions/" + batch
    sub = get(endpoint)
    require(sub["id"] == batch and sub["handle"] == HANDLE, "unexpected submission owner")
    require([r["entryHash"] for r in sub["receipts"] if r["seq"] == SEQ] == [row["entryHash"]], "submission does not contain this receipt")
    manifest = sub["manifest"].encode()
    require(("file " + PATH + " " + BLOB + " " + SHA256).encode() in manifest.splitlines(), "manifest omits the checked source")
    signature = sub["signature"].encode()
    armor = b"".join(line for line in signature.splitlines() if not line.startswith(b"-----"))
    require(digest(base64.b64decode(armor, validate=True)) == sig_digest, "SSH signature digest disagrees")
    public_keys = fetch("https://github.com/tharunekam.keys").decode().splitlines()
    allowed = "".join(HANDLE + " " + key + "\n" for key in public_keys if key.strip())
    with tempfile.TemporaryDirectory() as temp:
        root = Path(temp)
        keys = root / "allowed"
        signed = root / "manifest.sig"
        keys.write_bytes(allowed.encode())
        signed.write_bytes(signature)
        cmd = ["ssh-keygen", "-Y", "verify", "-f", str(keys), "-I", HANDLE,
               "-n", "lefttosolve-submit", "-s", str(signed)]
        checked = subprocess.run(cmd, input=manifest, capture_output=True, check=True)
    main_sha = get(GITHUB + "/git/ref/heads/main")["object"]["sha"]
    try:
        canonical = get(GITHUB + "/contents/" + PATH + "?ref=" + main_sha)
        canonical_blob = canonical["sha"]
    except HTTPError as error:
        if error.code != 404:
            raise
        canonical_blob = None
    result = {"seq": SEQ, "observed_at": datetime.now(timezone.utc).isoformat(),
              "worker_commit": os.environ["GITHUB_SHA"], "run": os.environ["GITHUB_RUN_ID"],
              "ledger_url": url, "ledger": row, "previous_ledger_url": previous_url, "previous_ledger": previous,
              "submission_url": endpoint, "submission": sub, "public_keys_url": "https://github.com/tharunekam.keys",
              "manifest_sha256": digest(manifest), "signature_namespace": "lefttosolve-submit",
              "signature_exit": checked.returncode, "signature_stdout": checked.stdout.decode(),
              "signature_stderr": checked.stderr.decode(), "canonical_main": main_sha, "canonical_blob": canonical_blob}
    output.write_bytes((json.dumps(result, indent=2, ensure_ascii=False) + "\n").encode())
    print("Authenticated receipt", SEQ, "canonical blob", canonical_blob)

if __name__ == "__main__":
    main(Path(sys.argv[1]))
