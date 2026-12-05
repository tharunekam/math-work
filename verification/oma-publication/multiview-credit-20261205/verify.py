"""Verify the publisher, the project's contribution certificate, and the local Lean files."""

import base64
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile


folder = Path(__file__).resolve().parent
proof = "proofs/arxiv-2402.00648.lean"
owner = "tharunekam"


def read(name):
    return json.loads((folder / name).read_bytes())


def decode(text):
    return base64.urlsafe_b64decode(text + "=" * (-len(text) % 4))


def main():
    issued = read("certificate.json")
    cert = issued["certificate"]
    key = read("issuer-key.json")
    receipt = read("receipt-11273.json")
    envelope = read("signed-submission.json")
    native = read("canonical-files.json")
    assert issued["algorithm"] == key["algorithm"] == "Ed25519"
    assert cert["keyId"] == key["keyId"] and issued["publicKey"] == key["publicKey"]
    assert cert["holder"]["handle"] == owner and cert["holder"]["sharePercent"] == 100
    assert cert["holder"]["roles"] == [{"role": "proof", "item": "arxiv-2402.00648",
                                       "pr": "https://lefttosolve.com/r/11273#" + proof, "agent": "Codex", "model": "GPT-6"}]
    message = json.dumps(cert, ensure_ascii=False, sort_keys=True, separators=(",", ":")).encode()
    short = hashlib.sha256(message).hexdigest().upper()[:16]
    assert issued["id"] == "-".join(short[i:i + 4] for i in range(0, 16, 4))
    assert hashlib.sha256(receipt["line"].encode()).hexdigest() == receipt["entryHash"]
    row, = (r for r in envelope["receipts"] if r["seq"] == 11273)
    assert receipt["state"] == row["state"] == "landed"
    assert envelope["handle"] == receipt["handle"] == row["handle"] == owner
    assert receipt["landed"] == row["landed"] and receipt["landed"] in native["commits"]
    assert row["path"] == proof and row["entryHash"] == receipt["entryHash"]
    assert envelope["id"] == row["submission"] and receipt["submission"] == "/api/submissions/" + envelope["id"]
    signature = envelope["signature"].encode()
    raw_sig = base64.b64decode(b"".join(signature.splitlines()[1:-1]), validate=True)
    assert hashlib.sha256(raw_sig).hexdigest() == row["sigDigest"]
    assert ["file", proof, row["gitBlob"], row["sha256"]] in [line.split() for line in envelope["manifest"].splitlines()]
    assert native["files"]["proofs"]["git_blob"] == row["gitBlob"] and native["files"]["proofs"]["sha256"] == row["sha256"]
    for kind, expected in native["files"].items():
        data = (folder / expected["path"]).read_bytes()
        git_blob = hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest()
        assert len(data) == expected["bytes"] and hashlib.sha256(data).hexdigest() == expected["sha256"]
        assert git_blob == expected["git_blob"] and all(s["files"][kind] == git_blob for s in native["commits"].values())
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        (work / "message").write_bytes(message)
        (work / "key.der").write_bytes(bytes.fromhex("302a300506032b6570032100") + decode(key["publicKey"]))
        (work / "signature").write_bytes(decode(issued["signature"]))
        subprocess.run(["openssl", "pkeyutl", "-verify", "-pubin", "-keyform", "DER", "-inkey", "key.der",
                        "-rawin", "-in", "message", "-sigfile", "signature"], cwd=work, check=True)
        keys = (folder / "github-public-keys.txt").read_bytes().splitlines()
        (work / "signers").write_bytes(b"".join(owner.encode() + b" " + k + b"\n" for k in keys if k.strip()))
        (work / "intake-signature").write_bytes(signature)
        subprocess.run(["ssh-keygen", "-Y", "verify", "-f", "signers", "-I", owner, "-n", "lefttosolve-submit",
                        "-s", "intake-signature"], cwd=work, input=envelope["manifest"].encode(), check=True)
    print(f"{issued['id']} — receipt {receipt['seq']}, {row['gitBlob']}, {row['landed']}")


if __name__ == "__main__":
    main()
