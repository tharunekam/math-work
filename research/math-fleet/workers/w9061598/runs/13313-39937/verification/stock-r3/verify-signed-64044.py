"""Replay the public signed receipt and its binding to the immutable accepted source."""
import base64
import hashlib
import json
from pathlib import Path
import struct
import subprocess
import tempfile

root = Path(__file__).resolve().parent
receipt = json.loads((root / "signed-64044.json").read_text())
checks = json.loads((root / "signed-64044-cryptographic-check.json").read_text())
entry = receipt["receipt"]
manifest = receipt["signedManifest"].encode("utf-8")
signature = root / "signed-64044.sshsig"
armor = signature.read_text().splitlines()
assert armor[0] == "-----BEGIN SSH SIGNATURE-----" and armor[-1] == "-----END SSH SIGNATURE-----"
wire = base64.b64decode("".join(armor[1:-1]), validate=True)
assert hashlib.sha256(wire).hexdigest() == entry["sigDigest"] == checks["rawSshsigSha256"]
assert hashlib.sha512(manifest).hexdigest() == checks["manifestHash"]
assert wire.startswith(b"SSHSIG"+struct.pack(">I",1))
size = struct.unpack(">I",wire[10:14])[0]
key = wire[14:14+size]
fingerprint = "SHA256:" + base64.b64encode(hashlib.sha256(key).digest()).decode().rstrip("=")
assert fingerprint == checks["keyFingerprint"] == "SHA256:BPZ5tShDqMW9LvLWz0IW851Kb0ov3jOdU8JFh5Et+Mc"
assert entry["handle"] == "tharunekam" and entry["seq"] == 64044
assert f"file {entry['path']} {entry['gitBlob']} {entry['sha256']}\n".encode() in manifest
assert hashlib.sha256(receipt["receiptCanonicalLine"].encode()).hexdigest() == entry["entryHash"]
assert hashlib.sha256(receipt["precedingReceiptCanonicalLine"].encode()).hexdigest() == entry["prevHash"]
assert receipt["stock"]["blob"] == entry["gitBlob"] and receipt["stock"]["sha256"] == entry["sha256"]
with tempfile.TemporaryDirectory() as folder:
    allowed = Path(folder)/"allowed_signers"
    allowed.write_text("tharunekam ssh-rsa "+base64.b64encode(key).decode()+"\n")
    subprocess.run(["ssh-keygen","-Y","verify","-f",str(allowed),"-I","tharunekam","-n","lefttosolve-submit","-s",str(signature)],input=manifest,check=True)
print("Receipt 64044 matches the stock-passing source, predecessor, raw SSHSIG digest and registered public-key fingerprint.")
