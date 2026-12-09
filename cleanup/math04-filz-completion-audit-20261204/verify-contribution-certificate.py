#!/usr/bin/env python3
"""Verify the site's contribution certificate against its separately published key.

The JSON values were transcribed from the public site's JSON response. Signature
verification binds the signed object despite irrelevant JSON formatting changes.
This verifies an issuer statement, not a fresh Lean run or a statement review.
"""
import base64
import hashlib
import json
from datetime import datetime, timezone
from pathlib import Path
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PublicKey

HERE = Path(__file__).resolve().parent
def require(test, message):
    if not test:
        raise ValueError(message)
def decode(text):
    return base64.urlsafe_b64decode(text + "="*((-len(text)) % 4))
def main():
    cert_path, key_path = HERE/"contribution-certificate.json", HERE/"certificate-key.json"
    signed, authority = json.loads(cert_path.read_text()), json.loads(key_path.read_text())
    cert = signed["certificate"]
    require(signed["algorithm"] == authority["algorithm"] == "Ed25519", "Algorithm mismatch")
    require(cert["issuer"] == authority["issuer"] == "lefttosolve.com", "Issuer mismatch")
    require(cert["keyId"] == authority["keyId"] == "lts-ed25519-2026-11", "Key ID mismatch")
    require(signed["publicKey"] == authority["publicKey"], "Public key mismatch")
    require(cert["problem"]["id"] == "arxiv-1804.07104", "Wrong target")
    require(cert["holder"]["handle"] == "tharunekam", "Wrong holder")
    require(cert["holder"]["roles"][0]["pr"] ==
            "https://github.com/lefttosolve2/open-math-agents/pull/140472", "Wrong PR")
    canonical = json.dumps(cert, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode("utf-8")
    key, signature = decode(authority["publicKey"]), decode(signed["signature"])
    require(len(key) == 32 and len(signature) == 64, "Wrong key/signature length")
    Ed25519PublicKey.from_public_bytes(key).verify(signature, canonical)
    receipt = {
        "checked_at_utc": datetime.now(timezone.utc).isoformat(),
        "status": "signature_valid",
        "certificate_id": signed["id"],
        "certificate_sha256": hashlib.sha256(cert_path.read_bytes()).hexdigest(),
        "canonical_signed_object_sha256": hashlib.sha256(canonical).hexdigest(),
        "key_document_sha256": hashlib.sha256(key_path.read_bytes()).hexdigest(),
        "script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "source_certificate": "https://lefttosolve.com/api/certificate?download=1&handle=tharunekam&problem=arxiv-1804.07104",
        "source_key": "https://lefttosolve.com/certificate-key.json",
        "root_pr": cert["holder"]["roles"][0]["pr"],
        "official_issuer_attestation": cert["checkedBy"],
        "firstSolution": cert["firstSolution"],
        "scope": "Authentication of the site's signed acceptance and contribution object",
        "limits": [
            "This certificate does not encode the proof source SHA-256 or exact checker log.",
            "The separate problem page still reports statement fidelity and novelty review pending.",
            "Issuer authentication is not an independent Lean run or community review vote.",
            "The site's contribution accounting is distinct from the source's mathematical attribution."
        ]
    }
    (HERE/"contribution-certificate-verification.json").write_text(json.dumps(receipt, indent=2)+"\n")
    print(json.dumps(receipt, indent=2))
if __name__ == "__main__":
    main()
