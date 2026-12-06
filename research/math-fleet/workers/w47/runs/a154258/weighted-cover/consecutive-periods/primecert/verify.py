"""Produce and independently reload every PARI primality certificate in the pinned input."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

HERE = Path(__file__).resolve().parent
SOURCE = HERE / "candidates.json"
OUT = HERE / "received"
EXPECTED_BLOB = "591e0924b8282db604e34bffd30aad0b41350512"
OUT.mkdir(exist_ok=True)
payload = SOURCE.read_bytes()
header = f"blob {len(payload)}\0".encode()
if hashlib.sha1(header + payload).hexdigest() != EXPECTED_BLOB:
    raise SystemExit("unexpected candidate input")

def run_gp(commands):
    invocation = ["gp", "-q", "-f", "-s", "500000000"]
    process = subprocess.run(invocation, input=commands, text=True, capture_output=True, timeout=240)
    if process.returncode or process.stderr.strip():
        raise RuntimeError(f"GP failed with {process.returncode}: {process.stderr}")
    return process.stdout.strip()

version = subprocess.run(["gp", "--version"], text=True, capture_output=True, check=True)
data = json.loads(payload)
entries = []
for row in data:
    number = row["candidate"]
    if re.fullmatch(r"[1-9][0-9]+", number) is None:
        raise ValueError("invalid decimal candidate")
    definition = f"n={number}; c=primecert(n);"
    commands = definition + 'if(c==0,print("COMPOSITE"),if(!primecertisvalid(c),error("invalid"));print("CERT ",c));\nquit\n'
    raw = run_gp(commands)
    if raw == "COMPOSITE":
        check = run_gp(f'print(isprime({number}));\nquit\n')
        if check != "0":
            raise ValueError("composite status contradicted")
        entries.append({**row, "status": "composite"})
        continue
    if not raw.startswith("CERT "):
        raise ValueError("missing primality certificate")
    certificate_text = raw[5:]
    certificate = json.loads(certificate_text)
    certified_number = certificate if isinstance(certificate, int) else certificate[0][0]
    if certified_number != int(number):
        raise ValueError("certificate source integer mismatch")
    check = run_gp(f'c={certificate_text};print(primecertisvalid(c));\nquit\n')
    if check != "1":
        raise ValueError("certificate reload failed")
    relative = "d" + str(row["normalized_period"]) + "-" + hashlib.sha256(number.encode()).hexdigest()[:12] + ".json"
    encoded = (certificate_text + "\n").encode()
    (OUT / relative).write_bytes(encoded)
    entries.append({**row, "status": "certified", "certificate": relative, "sha256": hashlib.sha256(encoded).hexdigest()})
    print(f"certified d={row['normalized_period']} digits={len(number)} sha256={entries[-1]['sha256']}", flush=True)
receipt = {"candidate_blob": EXPECTED_BLOB, "input_sha256": hashlib.sha256(payload).hexdigest(),
           "source_commit": os.environ.get("GITHUB_SHA", ""), "github_run_id": os.environ.get("GITHUB_RUN_ID", ""),
           "gp_version": (version.stdout + version.stderr).strip(), "generation": "primecert(n)",
           "independent_check": "fresh GP process, primecertisvalid(c) == 1", "entries": entries}
(OUT / "receipt.json").write_text(json.dumps(receipt, sort_keys=True, indent=2) + "\n")
