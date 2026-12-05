"""Verify the signed W126 receipt and retain the original clean-fork checker archive."""
import hashlib
import json
from pathlib import Path
import subprocess
from urllib.request import Request, urlopen
from zipfile import ZipFile

OUT = Path("evidence-out")
OUT.mkdir(exist_ok=True)
packet = json.loads(Path("research/math-fleet/workers/w126/delivery/direct-submitted-38540.json").read_text())
repeat = packet["repeat"]
target = packet["clean_branch"]["added_files"][0]
expected = {"seq": 38540, "path": target, "gitBlob": packet["source_git_blob"],
            "sha256": packet["source_sha256"], "handle": "tharunekam", "submission": "914a6df22d716fd3ecb22850"}

def require(condition, message):
    if not condition:
        raise ValueError(message)

def sha(data):
    return hashlib.sha256(data).hexdigest()

def read_public(url):
    with urlopen(Request(url, headers={"User-Agent": "math-work-evidence/1"}), timeout=45) as response:
        return response.read()

with ZipFile(OUT / "original.zip") as archive:
    names = archive.namelist()
    require(len(names) == len(set(names)), "duplicate archive member")
    require(sha((OUT / "original.zip").read_bytes()) == repeat["original_zip"]["digest"].split(":")[1], "archive digest")
    lines = archive.read("SHA256SUMS").decode().splitlines()
    checked = set()
    for line in lines:
        digest, name = line.split(maxsplit=1)
        name = name.lstrip("*").removeprefix("./")
        require(name in names and name not in checked and sha(archive.read(name)) == digest, "archive member " + name)
        checked.add(name)
    require(set(names) == checked | {"SHA256SUMS"}, "incomplete archive manifest")
    require(archive.read("checker.exit").strip() == b"0", "checker exit")
    require(archive.read("verdict.json") == Path("research/math-fleet/workers/w126/verification/clean-fork-47516477222/verdict.json").read_bytes(), "repeat verdict differs")
    require(archive.read("command.txt").decode().split() == repeat["command"], "different checker command")
    require(packet["source_sha256"] in archive.read("proof.sha256").decode(), "source SHA-256")
    require(packet["clean_branch"]["commit"] in archive.read("revisions.txt").decode(), "different clean fork commit")
    require(repeat["toolchain"] in archive.read("lean-version.txt").decode(), "different Lean build")
    archive_report = {"archive_sha256": sha((OUT / "original.zip").read_bytes()),
                      "verified_members": sorted(names),
                      "checker_stdout": archive.read("checker.stdout").decode(),
                      "checker_stderr": archive.read("checker.stderr").decode(), "exit": 0}
(OUT / "archive.json").write_text(json.dumps(archive_report, indent=2) + "\n")

raw = read_public(packet["submission"]["url"])
record = json.loads(raw)
require(record["id"] == expected["submission"] and record["handle"] == expected["handle"], "signed submission identity")
rows = [row for row in record["receipts"] if row.get("seq") == expected["seq"] or row.get("path") == target]
require(len(rows) == 1 and all(rows[0].get(k) == v for k, v in expected.items()), "signed receipt contents")
manifest = record["manifest"].encode()
require(manifest.splitlines()[:2] == [b"lefttosolve submission v1", b"handle tharunekam"], "signed manifest header")
prefix = f"file {target} ".encode()
require([line for line in manifest.splitlines() if line.startswith(prefix)] == [
    prefix + f"{expected['gitBlob']} {expected['sha256']}".encode()], "signed proof binding")
public_keys = read_public("https://github.com/tharunekam.keys").decode().splitlines()
keys = [key for key in public_keys if key.startswith(("ssh-", "ecdsa-", "sk-"))]
require(keys, "missing public account keys")
(OUT / "allowed-signers").write_text("".join("tharunekam " + key + "\n" for key in keys))
(OUT / "signature").write_text(record["signature"])
verify = subprocess.run(["ssh-keygen", "-Y", "verify", "-f", str(OUT / "allowed-signers"),
                         "-I", "tharunekam", "-n", "lefttosolve-submit", "-s", str(OUT / "signature")],
                        input=manifest, capture_output=True, check=True)
signature_output = (verify.stdout + verify.stderr).decode().strip()
require("SHA256:BPZ5tShDqMW9LvLWz0IW851Kb0ov3jOdU8JFh5Et+Mc" in signature_output, "unknown signing key fingerprint")
(OUT / "public-submission.json").write_bytes(raw)
(OUT / "manifest").write_bytes(manifest)
summary = {"sequence": expected["seq"], "observed_receipt": rows[0], "manifest_sha256": sha(manifest),
           "public_submission_sha256": sha(raw), "signature_verification": signature_output,
           "signature_namespace": "lefttosolve-submit", "archive": archive_report}
(OUT / "verified.json").write_text(json.dumps(summary, indent=2) + "\n")
print(json.dumps(summary, ensure_ascii=False))
