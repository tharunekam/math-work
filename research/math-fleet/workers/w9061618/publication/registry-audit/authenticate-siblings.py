"""Authenticate the two original W406 sibling filings and archive their signed envelope."""
import base64
import datetime
import hashlib
import json
import pathlib
import re
import subprocess
import urllib.request

out = pathlib.Path("signed-66960-66961")
out.mkdir(exist_ok=True)
expected = {
  "66960": [
    "proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.lean",
    "049dd83f2080dd07546aec48ba77b7259a2de43b",
    "74b7a2a2d1067c73b98a76b37575b2b42bd175c779c04d5f9e07c951598f5647"
  ],
  "66961": [
    "proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1.H4.lean",
    "bb6e3f84d4eed5d40d76adc8046c7027f6a8ed78",
    "eb9dbe3b31e002b5fc63f9c20fe5e74fcefe20a34fe93c62f39326cb397ba58a"
  ]
}
site = "https://www.lefttosolve.com"

def fetch(name, url):
    req = urllib.request.Request(url, headers={"User-Agent": "open-math-fleet-w406-public-receipt"})
    with urllib.request.urlopen(req, timeout=60) as res:
        raw = res.read()
    (out / name).write_bytes(raw)
    return raw

def digest(data):
    return hashlib.sha256(data).hexdigest()

ledger = json.loads(fetch("ledger.json", site + "/api/receipts?after=66958&limit=4"))
prev = None
records = []
for rawrow in ledger["receipts"]:
    line = rawrow["line"]
    version, seq, date, handle, path, blob, sha, batch, sig, prevhash = line.split()
    assert version == "r1" and rawrow["seq"] == int(seq)
    assert digest(line.encode()) == rawrow["entryHash"]
    if prev is not None:
        assert prevhash == prev["entryHash"] and int(seq) == prev["seq"] + 1
    prev = rawrow
    if seq in expected:
        assert handle == "tharunekam" and [path, blob, sha] == expected[seq]
        records.append(dict(seq=int(seq), path=path, handle=handle, gitBlob=blob, sha256=sha, receivedAt=date, submission=batch, sigDigest=sig, entryHash=rawrow["entryHash"], previous=prevhash))
assert {r["seq"] for r in records} == {66960,66961}
batches = {r["submission"] for r in records}
assert len(batches) == 1
bid = batches.pop()
assert re.fullmatch("[0-9a-f]+",bid)
b = json.loads(fetch("envelope.json",site + "/api/submissions/" + bid))
assert b["id"] == bid and b["handle"] == "tharunekam"
manifest, sig = b["manifest"].encode(), b["signature"].encode()
sig_hash = digest(base64.b64decode(b"".join(sig.strip().splitlines()[1:-1]),validate=True))
sigfile = out / "submission.sshsig"
sigfile.write_bytes(sig)
(out / "manifest.txt").write_bytes(manifest)
keys = fetch("github.keys","https://github.com/tharunekam.keys").decode().splitlines()
allow = out / "allowed-signers"
allow.write_bytes("".join("tharunekam " + k + "\n" for k in keys if k.strip()).encode())
verified = subprocess.run(["ssh-keygen","-Y","verify","-f",str(allow),"-I","tharunekam","-n","lefttosolve-submit","-s",str(sigfile)],input=manifest,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,check=True)
for row in records:
    assert row["sigDigest"] == sig_hash
    assert "file {path} {gitBlob} {sha256}".format(**row) in b["manifest"].splitlines()
    actual = next(v for v in b["receipts"] if v["seq"] == row["seq"])
    for k in ("gitBlob","sha256","handle","path","entryHash"):
        assert actual[k] == row[k]
    row["envelope_row"] = actual
result = {"observed_utc":datetime.datetime.now(datetime.timezone.utc).isoformat(),"batch":bid,"submission_state":b.get("state"),"rejected":b.get("rejected"),"records":records,"manifest_sha256":digest(manifest),"sshsig_sha256":sig_hash,"exit":verified.returncode,"stdout":verified.stdout.decode().strip()}
(out/"authenticated.json").write_bytes((json.dumps(result,indent=2)+"\n").encode())
print("AUTHENTICATED_W406 " + json.dumps(result,separators=(",",":")),flush=True)
