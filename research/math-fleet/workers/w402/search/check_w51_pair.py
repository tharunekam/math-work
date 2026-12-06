"""Kernel-check immutable, separately attributed W51 modules beside graph verification."""
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import time
import urllib.request

MODULES = {
    "potential": {
        "commit": "458c8885898ff539ad7e88bd6744e9971ecf4bb5",
        "file": "W51PairPotential.lean",
        "sha256": "b0492d77d1071d77f5c4d99456e9048baea7e37c94452aca016a38f7e895dac4",
        "git_blob": "06e387ea16b7ddacbec2ec55db01c104ed05ac40",
        "bytes": 8262,
        "namespace": "W51.PairPotential",
        "declarations": ["potential", "potential_bound", "potential_mod", "elapsed", "elapsed_bound"],
        "timeout": 300,
        "scope": "The waiting-time theorem assumes the per-transition weighted inequality.",
    },
    "kernel_bv": {
        "commit": "5f4876f88b00f03d2eb186e8d9e67e7c0c8030af",
        "file": "W51KernelBv.lean",
        "sha256": "7917674e2e8750f5abe5ba58a86155f6897590f71b60fecf1b0a546d75570675",
        "git_blob": "1206d7a18a568b75e2ad507c749201a4c6135a42",
        "bytes": 2574,
        "namespace": "W51.KernelBv",
        "declarations": ["odd_fourth"],
        "timeout": 60,
        "scope": "Kernel reduction of the LRAT checker for an eight-bit odd-fourth-power identity.",
    },
    "arithmetic": {
        "commit": "4fb7bfc526362beeb062f9f5a9b3c0f8b96a662b",
        "file": "W51MovingPairArithmetic.lean",
        "sha256": "dc5eeee424cf076afcc255bb04efe2e97438471bd96534d779bd999de9198490",
        "git_blob": "af75bbcf1bbabc872408f323fefa25d493264e92",
        "bytes": 899,
        "namespace": "W51.MovingPairArithmetic",
        "declarations": ["budget", "ready", "sufficient", "optimal_integer_constant", "eight_pairs"],
        "timeout": 60,
        "scope": "Natural-number arithmetic supporting the conditional moving-pair bound.",
    },
}
SOURCE_DIRECTORY = "research/math-fleet/workers/w51/runs/w51-rule30-20261205t0806z/candidate/seven-history/"
COMPILER = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"

def check(lean, output, kind="potential"):
    module = MODULES[kind]
    source_path = SOURCE_DIRECTORY + module["file"]
    output.mkdir(parents=True, exist_ok=True)
    receipt = {
        "repository": "tharunekam/math-work",
        "source_commit": module["commit"],
        "source_path": source_path,
        "source_sha256": module["sha256"],
        "source_git_blob": module["git_blob"],
        "source_bytes": module["bytes"],
        "scope": module["scope"],
        "complete_Rule30_proof": False,
        "accepted": False,
    }
    try:
        url = "https://raw.githubusercontent.com/tharunekam/math-work/" + module["commit"] + "/" + source_path
        with urllib.request.urlopen(url, timeout=60) as response:
            source = response.read()
        if len(source) != module["bytes"] or hashlib.sha256(source).hexdigest() != module["sha256"]:
            raise ValueError("W51 immutable source digest mismatch")
        header = ("blob " + str(len(source)) + "\0").encode()
        if hashlib.sha1(header + source).hexdigest() != module["git_blob"]:
            raise ValueError("W51 immutable source Git blob mismatch")
        file = output / module["file"]
        file.write_bytes(source)
        version = subprocess.run([str(lean), "--version"], capture_output=True, timeout=60)
        (output / "lean-version.log").write_bytes(version.stdout + version.stderr)
        receipt["version_command"] = [str(lean), "--version"]
        receipt["version_exit"] = version.returncode
        receipt["lean_version"] = version.stdout.decode()
        if version.returncode or "4.33.1" not in receipt["lean_version"] or COMPILER not in receipt["lean_version"]:
            raise ValueError("W51 compiler version mismatch")
        command = [str(lean), "-j1", "-o", file.with_suffix(".olean").name, file.name]
        receipt["command"] = command
        receipt["working_directory"] = str(output)
        receipt["started_utc"] = time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())
        started = time.monotonic()
        try:
            run = subprocess.run(command, cwd=output, capture_output=True, timeout=module["timeout"])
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
        expected = {module["namespace"] + "." + name for name in module["declarations"]}
        if set(audits) != expected:
            raise ValueError("W51 exported axiom audit is incomplete")
        allowed = {"propext", "Classical.choice", "Quot.sound"}
        if any(set(axioms) - allowed for axioms in audits.values()):
            raise ValueError("W51 axiom audit includes an unapproved assumption")
        receipt["axioms"] = audits
        receipt["olean_sha256"] = hashlib.sha256(file.with_suffix(".olean").read_bytes()).hexdigest()
        receipt["accepted"] = True
    except Exception as error:
        receipt["error"] = str(error)
        raise
    finally:
        (output / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    check(Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve(),
          sys.argv[3] if len(sys.argv) > 3 else "potential")
