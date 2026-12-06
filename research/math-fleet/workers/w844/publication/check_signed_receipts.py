"""Check receipt hashes and the signed manifest for the three A247824 sources."""
import base64
import hashlib
import json
from pathlib import Path
import re
import subprocess
import tempfile
import time
from urllib.request import Request, urlopen


def get(url):
    for attempt in range(3):
        try:
            request = Request(url, headers={"User-Agent": "A247824-receipt-verifier/1"})
            with urlopen(request, timeout=30) as response:
                return json.load(response)
        except OSError:
            if attempt == 2:
                raise
            time.sleep(2 ** attempt)


def digest(data):
    return hashlib.sha256(data).hexdigest()


source = json.loads(Path(__file__).with_name("first-three-status.json").read_text())
sources = {f["target_path"]: f for f in source["files"]}
owned = {r["receipt_ordinal"]: r["path"] for r in source["signed_intake"]["rows"]}
assert len(owned) == len(sources) == 3
site = "https://www.lefttosolve.com"
start = min(owned) - 2
ledger_url = f"{site}/api/receipts?after={start}&limit={max(owned) - start + 1}"
ledger = get(ledger_url)
messages = {}
previous = None
for seq, row in enumerate(ledger["receipts"], start + 1):
    assert seq == row["seq"]
    line = row["line"]
    version, n, at, handle, path, blob, sha, batch, sig, parent = line.split(" ")
    assert version == "r1" and n == str(seq)
    assert digest(line.encode()) == row["entryHash"]
    assert previous is None or parent == previous
    previous = row["entryHash"]
    if seq not in owned:
        continue
    assert owned[seq] == path and handle == "tharunekam"
    assert at == "2026-12-06T02:59:09.007Z" and re.fullmatch("[0-9a-f]{24}", batch)
    assert (blob, sha) == (sources[path]["blob"], sources[path]["sha256"])
    messages[seq] = (batch, sig, row["entryHash"])
assert set(messages) == set(owned)
batches = {}
states = {}
for batch in sorted({m[0] for m in messages.values()}):
    response = get(f"{site}/api/submissions/{batch}")
    assert response["id"] == batch and response["handle"] == "tharunekam"
    manifest = response["manifest"].encode()
    signature = response["signature"]
    if "BEGIN SSH SIGNATURE" in signature:
        raw = base64.b64decode("".join(s for s in signature.splitlines() if not s.startswith("-----")), validate=True)
        armor = signature.rstrip() + "\n"
    else:
        raw = base64.b64decode(signature, validate=True)
        encoded = base64.b64encode(raw).decode()
        armor = "-----BEGIN SSH SIGNATURE-----\n" + "\n".join(encoded[i:i+70] for i in range(0, len(encoded), 70)) + "\n-----END SSH SIGNATURE-----\n"
    with tempfile.TemporaryDirectory() as folder:
        sig_path = Path(folder) / "manifest.sig"
        sig_path.write_text(armor)
        ssh = subprocess.run(["ssh-keygen", "-Y", "check-novalidate", "-n", "lefttosolve-submit",
                              "-s", str(sig_path)], input=manifest, capture_output=True, check=True)
    nonce = next(line[6:] for line in manifest.decode().splitlines() if line.startswith("nonce "))
    assert digest(("tharunekam " + nonce).encode())[:24] == batch
    matching = [r for r in response["receipts"] if r["seq"] in owned]
    for r in matching:
        seq = r["seq"]
        target = owned[seq]
        s = sources[target]
        assert (r["path"], r["gitBlob"], r["sha256"]) == (target, s["blob"], s["sha256"])
        assert (r["submission"], r["sigDigest"], r["entryHash"]) == messages[seq]
        assert digest(raw) == r["sigDigest"]
        assert f"file {target} {s['blob']} {s['sha256']}" in manifest.decode().splitlines()
        states[str(seq)] = {"path": target, "state": r.get("state"), "landed": r.get("landed")}
    batches[batch] = {"official": response, "ssh_signature_check": (ssh.stdout + ssh.stderr).decode().strip()}
assert set(states) == {str(n) for n in owned}
result = {"ledger_url": ledger_url, "ledger": ledger, "submissions": batches, "files": states}
print("A247824_SIGNED_RECORD " + json.dumps(result, separators=(",", ":")))
