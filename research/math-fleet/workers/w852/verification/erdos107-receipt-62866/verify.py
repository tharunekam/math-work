import base64
import hashlib
import json
import re
import subprocess
import urllib.request
from pathlib import Path

out = Path("receipt")
out.mkdir(exist_ok=True)
target = "proofs/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.R1.H1.R1.H1.lean"
handle = "tharunekam"
base = "https://lefttosolve.com"
seq = 62866
def read(url, filename):
    req = urllib.request.Request(url, headers={"User-Agent": "math-work-public-ledger-verification"})
    with urllib.request.urlopen(req, timeout=45) as response:
        assert response.status == 200
        data = response.read()
    (out / filename).write_bytes(data)
    return data

def obj(url, filename):
    return json.loads(read(url, filename))

receipt = obj(f"{base}/r/{seq}", "receipt.json")
print("OFFICIAL_RECEIPT", json.dumps(receipt, sort_keys=True), flush=True)
assert (receipt["handle"], receipt["path"], receipt["seq"]) == (handle, target, seq)
fields = receipt["line"].split(" ")
assert len(fields) == 10 and fields[:5] == ["r1", str(seq), receipt["receivedAt"], handle, target]
digest = lambda b: hashlib.sha256(b).hexdigest()
assert digest(receipt["line"].encode()) == receipt["entryHash"]
assert re.fullmatch(r"/api/submissions/[a-zA-Z0-9_-]+", receipt["submission"])
assert receipt["submission"] == "/api/submissions/" + fields[7]
envelope = obj(base + receipt["submission"], "submission.json")
print("ENVELOPE_FIELDS", sorted(envelope), flush=True)
chain = obj(f"{base}/api/receipts?after={seq-2}&limit=2", "chain.json")["receipts"]
assert [row["seq"] for row in chain] == [seq-1, seq]
assert chain[-1]["line"] == receipt["line"] and chain[-1]["entryHash"] == receipt["entryHash"]
assert digest(chain[0]["line"].encode()) == chain[0]["entryHash"] == fields[9]
manifest = envelope["manifest"].encode()
signature = envelope["signature"].encode()
assert f"handle {handle}" in manifest.decode().splitlines()
assert f"file {target} {fields[5]} {fields[6]}" in manifest.decode().splitlines()
blocks = [line for line in signature.splitlines() if not line.startswith(b"-----")]
assert digest(base64.b64decode(b"".join(blocks), validate=True)) == fields[8]
(out / "manifest.txt").write_bytes(manifest)
(out / "signature.sshsig").write_bytes(signature)
keys = read(f"https://github.com/{handle}.keys", "public.keys").decode().splitlines()
(out / "allowed-signers").write_text("".join(f"{handle} {key}\n" for key in keys if key.strip()))
subprocess.run(["ssh-keygen","-Y","verify","-f",str(out/"allowed-signers"),"-I",handle,"-n","lefttosolve-submit","-s",str(out/"signature.sshsig")], input=manifest, check=True)
data = read(f"https://raw.githubusercontent.com/tharunekam/open-math-agents/b6d273e6d77a981d051c4ef612eb8c6bc627f9b4/{target}", "submitted.lean")
blob = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
assert len(data) == 94991 and blob == "5919513f0c97a944c76345f091bb51e725a8e1a7" and digest(data) == "cfdff129fdc0dadd48a814dcf9afad6e0389a3e303f486f37bcab3197823bcdf"
assert (fields[5], fields[6]) == (blob, digest(data)), "Official signed bytes differ from frozen stock proof"
print("MATCHED_SIGNED_SOURCE", seq, blob, digest(data), len(data), receipt.get("state"), receipt.get("landed"), flush=True)
