"""Verify two December 5 publisher manifests with the public GitHub signing keys."""

import base64
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile
from urllib.request import Request, urlopen


handle = "tharunekam"
folder = Path(__file__).resolve().parent
source = folder.parent
keys_url = "https://github.com/tharunekam.keys"
envelopes = [
    ("ee0d993dcf6b58b090e22c1d", 36119, 6),
    ("f33e8b473e6d4780e48d40d8", 36279, 4),
]


def read(url):
    with urlopen(Request(url, headers={"User-Agent": "Fleet receipt verifier"}), timeout=24) as response:
        return response.read()


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def main():
    result = []
    keys = read(keys_url)
    log = json.loads((source / "w68-signed-bridge-36118.json").read_bytes())
    entries = {entry["seq"]: entry for entry in log["receipts"]}
    with tempfile.TemporaryDirectory(dir=folder) as verification_dir:
        work = Path(verification_dir)
        signers = work / "allowed-signers"
        signers.write_bytes(b"".join(handle.encode() + b" " + key + b"\n" for key in keys.splitlines() if key.strip()))
        for identifier, start, count in envelopes:
            public_url = "https://lefttosolve.com/api/submissions/" + identifier
            raw = read(public_url)
            (source / ("w68-publisher-" + identifier + ".json")).write_bytes(raw)
            packet = json.loads(raw)
            assert (packet["id"], packet["handle"], packet["files"], packet["accepted"]) == (identifier, handle, count, count)
            assert not packet["rejected"] and packet["state"] == "live"
            signature = packet["signature"].encode()
            signature_file = work / "signature"
            signature_file.write_bytes(signature)
            digest = sha256(base64.b64decode(b"".join(signature.splitlines()[1:-1]), validate=True))
            argv = ["ssh-keygen", "-Y", "verify", "-f", "allowed-signers", "-I", handle,
                    "-n", "lefttosolve-submit", "-s", "signature"]
            proc = subprocess.run(argv, input=packet["manifest"].encode(), cwd=work, capture_output=True, check=True)
            manifested = [line.split()[1:] for line in packet["manifest"].splitlines() if line.startswith("file ")]
            rows = packet["receipts"]
            assert [row["seq"] for row in rows] == list(range(start, start + count))
            assert manifested == [[r["path"], r["gitBlob"], r["sha256"]] for r in rows]
            for row in rows:
                assert row["submission"] == identifier and row["sigDigest"] == digest and row["handle"] == handle
                entry = entries[row["seq"]]
                fields = entry["line"].split()
                assert entry["entryHash"] == row["entryHash"] and fields[4:9] == [
                    row["path"], row["gitBlob"], row["sha256"], identifier, digest]
            result.append({"url": public_url, "raw_sha256": sha256(raw), "owner": handle,
                           "keys_url": keys_url, "keys_sha256": sha256(keys), "signature_sha256": digest,
                           "argv": argv, "stdin": "verbatim UTF-8 manifest from public response",
                           "exit": proc.returncode, "stdout": proc.stdout.decode(), "stderr": proc.stderr.decode(),
                           "receipts": [{"seq": r["seq"], "path": r["path"], "state": r["state"]} for r in rows]})
    (folder / "verified-signatures.json").write_text(json.dumps(result, indent=2) + "\n")
    for envelope in result:
        print(envelope["url"], envelope["stdout"].strip(), [r["state"] for r in envelope["receipts"]])


if __name__ == "__main__":
    main()
