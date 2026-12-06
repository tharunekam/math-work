"""Kernel-check the exact W51 conditional potential module beside graph verification."""
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import time
import urllib.request

COMMIT = "3e56088465548c57965fb8dce6f7bc8bc28730bf"
SOURCE = "research/math-fleet/workers/w51/runs/w51-rule30-20261205t0806z/candidate/seven-history/W51PairPotential.lean"
SHA256 = "68493b9cf8166454d994ff018b2b8e3b818a463ed0cc86372c3bc8ffd400dfcd"
GIT_BLOB = "6b625cd1f2ae7d0fae7b103bf1ddf4aa0aa0222f"
COMPILER = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
DECLARATIONS = [
    "potential", "potential_bound", "potential_mod", "elapsed", "elapsed_bound",
]


def check(lean, output):
    output.mkdir(parents=True, exist_ok=True)
    receipt = {
        "repository": "tharunekam/math-work",
        "source_commit": COMMIT,
        "source_path": SOURCE,
        "source_sha256": SHA256,
        "source_git_blob": GIT_BLOB,
        "source_bytes": 8221,
        "scope": "The waiting-time theorem assumes the per-transition weighted inequality.",
        "complete_Rule30_proof": False,
        "accepted": False,
    }
    try:
        url = "https://raw.githubusercontent.com/tharunekam/math-work/" + COMMIT + "/" + SOURCE
        with urllib.request.urlopen(url, timeout=60) as response:
            source = response.read()
        if len(source) != 8221 or hashlib.sha256(source).hexdigest() != SHA256:
            raise ValueError("W51 immutable source digest mismatch")
        header = ("blob " + str(len(source)) + "\0").encode()
        if hashlib.sha1(header + source).hexdigest() != GIT_BLOB:
            raise ValueError("W51 immutable source Git blob mismatch")
        file = output / "W51PairPotential.lean"
        file.write_bytes(source)
        version = subprocess.run([str(lean), "--version"], capture_output=True, timeout=60)
        (output / "lean-version.log").write_bytes(version.stdout + version.stderr)
        receipt["version_command"] = [str(lean), "--version"]
        receipt["version_exit"] = version.returncode
        receipt["lean_version"] = version.stdout.decode()
        if version.returncode or "4.33.1" not in receipt["lean_version"] or COMPILER not in receipt["lean_version"]:
            raise ValueError("W51 compiler version mismatch")
        command = [str(lean), "-j1", "-o", "W51PairPotential.olean", file.name]
        receipt["command"] = command
        receipt["working_directory"] = str(output)
        receipt["started_utc"] = time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())
        started = time.monotonic()
        try:
            run = subprocess.run(command, cwd=output, capture_output=True, timeout=300)
            stdout, stderr, exit_code = run.stdout, run.stderr, run.returncode
        except subprocess.TimeoutExpired as error:
            stdout, stderr, exit_code = error.stdout or b"", error.stderr or b"", 124
        receipt["elapsed_seconds"] = time.monotonic() - started
        receipt["exit"] = exit_code
        receipt["finished_utc"] = time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())
        (output / "lean.stdout").write_bytes(stdout)
        (output / "lean.stderr").write_bytes(stderr)
        print(stdout.decode(), end="")
        print(stderr.decode(), end="", file=sys.stderr)
        if exit_code:
            raise RuntimeError("W51 Lean command failed with exit " + str(exit_code))
        audits = {}
        pattern = r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|(does not depend on any axioms))"
        for name, axioms, _ in re.findall(pattern, stdout.decode()):
            audits[name] = [axiom.strip() for axiom in axioms.split(",") if axiom.strip()]
        expected = {"W51.PairPotential." + name for name in DECLARATIONS}
        if set(audits) != expected:
            raise ValueError("W51 exported axiom audit is incomplete")
        allowed = {"propext", "Classical.choice", "Quot.sound"}
        if any(set(axioms) - allowed for axioms in audits.values()):
            raise ValueError("W51 axiom audit includes an unapproved assumption")
        receipt["axioms"] = audits
        receipt["olean_sha256"] = hashlib.sha256((output / "W51PairPotential.olean").read_bytes()).hexdigest()
        receipt["accepted"] = True
    except Exception as error:
        receipt["error"] = str(error)
        raise
    finally:
        (output / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    check(Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve())
