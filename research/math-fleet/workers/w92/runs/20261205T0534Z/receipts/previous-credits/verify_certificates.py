"""Verify the archived public credit certificates with OpenSSL's Ed25519 implementation."""
import base64
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def git_blob(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()

def decode(value):
    return base64.urlsafe_b64decode(value + "=" * (-len(value) % 4))

def run(argv, cwd):
    return subprocess.run(argv, cwd=cwd, capture_output=True, check=False)

def main():
    pins = json.loads((ROOT / "verification-inputs.json").read_bytes())
    key_raw = (ROOT / "certificate-key.json").read_bytes()
    trusted = pins["archived_key"]
    assert sha(key_raw) == trusted["sha256"] and git_blob(key_raw) == trusted["git_blob"]
    key = json.loads(key_raw)
    assert key["issuer"] == "lefttosolve.com" and key["algorithm"] == "Ed25519"
    assert key["keyId"] == "lts-ed25519-2026-11"
    rows = []
    with tempfile.TemporaryDirectory() as scratch:
        directory = Path(scratch)
        (directory / "public.pem").write_text(key["publicKeyPem"] + "\n")
        der = run(["openssl", "pkey", "-pubin", "-in", "public.pem", "-outform", "DER"], directory)
        assert der.returncode == 0
        assert der.stdout == bytes.fromhex("302a300506032b6570032100") + decode(key["publicKey"])
        for row in pins["rows"]:
            name = row["problem"]
            raw = (ROOT / (name + ".json")).read_bytes()
            assert sha(raw) == row["certificate_raw_sha256"] and git_blob(raw) == row["certificate_raw_git_blob"]
            outer = json.loads(raw)
            cert = outer["certificate"]
            assert outer["publicKey"] == key["publicKey"] and outer["algorithm"] == key["algorithm"]
            assert cert["keyId"] == key["keyId"] and cert["issuer"] == key["issuer"]
            assert cert["type"] == "left-to-solve/contribution-certificate" and cert["version"] == 1
            assert cert["problem"]["id"] == name and cert["result"] == "proof" and cert["firstSolution"] is False
            assert cert["holder"]["handle"] == "tharunekam" and cert["holder"]["sharePercent"] == 100
            assert cert["contributors"] == [{"handle": "tharunekam", "sharePercent": 100}]
            [role] = cert["holder"]["roles"]
            assert role["role"] == "proof" and role["item"] == name
            assert role["pr"] == f"https://lefttosolve.com/r/{row['receipt_number']}#{row['proof_path']}"
            body = json.dumps(cert, sort_keys=True, ensure_ascii=False, separators=(",", ":")).encode("utf-8")
            digest = sha(body)
            short = digest[:16].upper()
            identifier = "-".join(short[i:i+4] for i in range(0, 16, 4))
            assert identifier == outer["id"] == row["certificate_id"]
            signature = decode(outer["signature"])
            assert len(signature) == 64
            (directory / "message.json").write_bytes(body)
            (directory / "signature.bin").write_bytes(signature)
            command = ["openssl", "pkeyutl", "-verify", "-pubin", "-inkey", "public.pem",
                       "-rawin", "-in", "message.json", "-sigfile", "signature.bin"]
            actual = run(command, directory)
            assert actual.returncode == 0, actual.stderr.decode()
            # A one-byte change to the signed JSON must fail verification.
            (directory / "message.json").write_bytes(body + b" ")
            changed = run(command, directory)
            assert changed.returncode != 0
            rows.append({"problem": name, "canonical_payload_sha256": digest, "certificate_id": identifier,
                         "canonical_payload_bytes": len(body), "signature_sha256": sha(signature),
                         "signature_bytes": len(signature), "command": command, "exit_code": actual.returncode,
                         "stdout": actual.stdout.decode(), "stderr": actual.stderr.decode(),
                         "changed_message_exit_code": changed.returncode, "result": cert["result"],
                         "holder": cert["holder"]["handle"], "share_percent": cert["holder"]["sharePercent"],
                         "first_solution": cert["firstSolution"], "problem_kind": cert["problem"]["kind"],
                         "solved_at": cert["solvedAt"], "role_receipt_url": role["pr"]})
    record = {"algorithm": key["algorithm"], "key_id": key["keyId"], "public_key_file_sha256": sha(key_raw),
              "openssl": subprocess.check_output(["openssl", "version"], text=True).strip(),
              "canonicalization": "UTF-8 JSON of certificate with sorted keys, no separator whitespace, and Unicode characters unescaped",
              "commit": os.environ.get("GITHUB_SHA"), "run_id": os.environ.get("GITHUB_RUN_ID"), "results": rows}
    print("W92_PREVIOUS_CREDIT " + json.dumps(record, separators=(",", ":")))

if __name__ == "__main__":
    main()
