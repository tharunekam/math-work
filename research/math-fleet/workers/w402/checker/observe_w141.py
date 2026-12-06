"""Read and authenticate W141's own original six-file signed packet."""
from pathlib import Path
import hashlib
import json
import subprocess
import sys
import urllib.request


def read(url):
    request = urllib.request.Request(url, headers={"User-Agent": "W402-graph-verifier"})
    with urllib.request.urlopen(request, timeout=30) as response:
        return response.read()


def main(out):
    out.mkdir(parents=True, exist_ok=True)
    raw = read("https://www.lefttosolve.com/api/submissions/fe43ccb89e449221d4f9f600")
    (out/"submission.json").write_bytes(raw)
    data = json.loads(raw)
    row = next(r for r in data["receipts"] if r["seq"] == 43101)
    if (data["handle"] != "tharunekam" or data["accepted"] != 6 or data["state"] != "live" or
        row["gitBlob"] != "2745b3db942582a735056c3becf01ca8dd119faf" or
        row["sha256"] != "7b250e8625be9c1c7944151220f7e6f6f32be26a4171fbccaa6f67ae10ac13a3"):
        raise ValueError("registered W141 proof or signer differs")
    manifest = data["manifest"].encode("utf-8")
    if hashlib.sha256(manifest).hexdigest() != "8f839a0dbba89739663258d6df9242b35716d64581088871cfe9902e808305c0":
        raise ValueError("archived signed manifest differs")
    if f"file {row['path']} {row['gitBlob']} {row['sha256']}" not in data["manifest"].splitlines():
        raise ValueError("receipt path is absent from the signed manifest")
    (out/"manifest").write_bytes(manifest)
    (out/"signature").write_bytes(data["signature"].encode("ascii"))
    keys = read("https://github.com/tharunekam.keys").decode("ascii").splitlines()
    (out/"signers").write_text("".join("tharunekam "+k+"\n" for k in keys), "ascii")
    command = ["ssh-keygen", "-Y", "verify", "-f", str(out/"signers"), "-I", "tharunekam",
               "-n", "lefttosolve-submit", "-s", str(out/"signature")]
    result = subprocess.run(command, input=manifest, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    (out/"verify.log").write_bytes(result.stdout)
    if result.returncode or b"SHA256:BPZ5tShDqMW9LvLWz0IW851Kb0ov3jOdU8JFh5Et+Mc" not in result.stdout:
        raise ValueError("signature verification failed")
    print("W141_ORIGINAL_SIGNED_FILE", json.dumps(row, sort_keys=True))


if __name__ == "__main__":
    main(Path(sys.argv[1]))
