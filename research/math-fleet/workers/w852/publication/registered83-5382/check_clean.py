"""Run the stock checker on the exact registered leaves and keep one receipt per proof."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess

packet = Path(os.environ["PACKET"]).resolve()
project = Path("checker").resolve()
results = Path("results").resolve()
request = json.loads((packet / "request.json").read_bytes())


def git(*args):
    return subprocess.check_output(["git", *args], cwd=project, text=True).strip()


def capture(args, directory, label):
    run = subprocess.run(args, cwd=project, capture_output=True)
    (directory / (label + ".stdout")).write_bytes(run.stdout)
    (directory / (label + ".stderr")).write_bytes(run.stderr)
    (directory / (label + "-command.json")).write_text(
        json.dumps({"command": args, "exit": run.returncode}, indent=2) + "\n")
    if run.returncode:
        print(run.stderr.decode(errors="replace")[-3000:], flush=True)
    return run.returncode


base = request["canonical"]
candidate = git("rev-parse","HEAD")
assert candidate == request["base"]
assert set(git("diff","--no-renames","--name-status",base,candidate).splitlines()) == {"A\tproofs/"+name for name in request["proofs"]}
for name, digest in request["proofs"].items():
    committed = subprocess.check_output(["git","show",candidate+":proofs/"+name],cwd=project)
    assert hashlib.sha256(committed).hexdigest() == digest
    assert committed == (packet/"proofs"/name).read_bytes()
rejected = []
for name, digest in request["proofs"].items():
    target = name.removesuffix(".lean")
    parent, leaf = target.rsplit(".", 1)
    expected = "OMA.R_" + parent.replace(".", "_") + "." + leaf
    path = "proofs/" + name
    directory = results / target
    directory.mkdir()
    shutil.copyfile(packet / path, directory / "submitted.lean")
    receipt_path = directory / "verdict.json"
    for label, command in [
        ("checkout", ["python3", "-I", "tools/proof_checkout.py", path]),
        ("lint", ["python3", "-I", "tools/lint.py", path, "data/catalog.json"]),
        ("checker", ["bash", "tools/check.sh", path, str(receipt_path)]),
    ]:
        if capture(command, directory, label):
            rejected.append(target)
            break
    else:
        receipt = json.loads(receipt_path.read_bytes())
        if not (receipt.get("ok") is True and receipt.get("errors") == [] and receipt.get("verdict") == "accepted"
                and receipt.get("theorem") == "OMA.solution" and receipt.get("target") == expected):
            rejected.append(target)
            print(str(receipt.get("log", ""))[-6000:], flush=True)
    row = dict(target=target, base=base, commit=candidate, sha256=digest,
               lean=(results / "lean-version.txt").read_text().strip(), accepted=target not in rejected)
    (directory / "provenance.json").write_text(json.dumps(row, indent=2) + "\n")
    print(json.dumps(row), flush=True)
if rejected:
    raise SystemExit("Unaccepted leaves: " + ", ".join(rejected))
