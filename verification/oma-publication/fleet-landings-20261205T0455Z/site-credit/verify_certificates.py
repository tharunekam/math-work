"""Usage: python verify_certificates.py (requires cryptography)."""
import base64
import hashlib
import json
from pathlib import Path
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PublicKey

root = Path(__file__).resolve().parent

def decode(s):
    return base64.urlsafe_b64decode(s + "=" * (-len(s) % 4))

key = json.loads((root / "certificate-key.json").read_text())
public = Ed25519PublicKey.from_public_bytes(decode(key["publicKey"]))
for name in ("oeis-a262242", "oeis-a263190"):
    signed = json.loads((root / (name + ".json")).read_text())
    cert = signed["certificate"]
    assert signed["algorithm"] == key["algorithm"] == "Ed25519"
    assert signed["publicKey"] == key["publicKey"] and cert["keyId"] == key["keyId"]
    message = json.dumps(cert, ensure_ascii=False, sort_keys=True, separators=(",", ":")).encode()
    public.verify(decode(signed["signature"]), message)
    digest = hashlib.sha256(message).hexdigest().upper()[:16]
    assert signed["id"] == "-".join(digest[i:i + 4] for i in range(0, 16, 4))
    assert cert["problem"]["id"] == name and cert["holder"]["handle"] == "tharunekam"
    assert cert["holder"]["sharePercent"] == 100
    print(name, signed["id"], "Ed25519 OK", cert["holder"]["handle"], cert["holder"]["sharePercent"], cert["problem"]["kind"], cert["firstSolution"])
