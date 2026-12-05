"""Rebuild and check the registered Silverman theorem from three accepted sources."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys


ROOT = "EllipticDivisibilitySequence.silverman_eds_primitive_prime_divisors"
MODULE = "FormalConjectures.Wikipedia.EllipticDivisibilitySequence"
REDUCTION = "OMA.R_" + ROOT.replace(".", "_") + "_R1"
ROOT_PATH = "proofs/" + ROOT + ".lean"
PATHS = {
    "R1": "reductions/" + ROOT + ".R1.lean",
    "H1": "proofs/" + ROOT + ".R1.H1.lean",
    "H2": "proofs/" + ROOT + ".R1.H2.lean",
}
PINS = {
  "R1": [
    "4d1d77cd80dc89691f30a2f48121ee4504febd3d",
    "6903dd823cf01ef25b44b0f4de3843e27cf54a1eaed24ea9cda49eb391214dac"
  ],
  "H1": [
    "f754e9beb8dd8e3670a770ebd0619b5e5deb21bf",
    "695adf2c16e349012f637b44418dcab64e4df992dc9f9535d0dc623bd63c52de"
  ],
  "H2": [
    "18a2657f4feb6189e96a4ea56ee82006ca936492",
    "29591210e4af434aa04a0679da4b3a382ca9fce0dcdba74bd7ef352a33669831"
  ],
  "Formal": [
    "45cb0a6ca70585307ea50ec381af861fa661fc5e",
    "80b668192dd3f11c8ff5a119a4c405119acc20a4ba21d97f1b2cb2cedf83fdec"
  ],
  "Replay": [
    "1563a278aaea2d73f90c8abbfdee0ffb5f92979a",
    "7a3bab0a3962cbb103c14978290a73837808f079c112097e3c0051c780c806d7"
  ]
}
BANNER = "/-!\nInternal replay of Silverman's registered primitive divisor theorem.\nR1 is by @steveDOTdigital, H1 by @ovolee37, and this H2 source is the\naccepted #177120 by @tharunekam. Its original child credits are retained.\n-/\n"


def fingerprint(data):
    header = f"blob {len(data)}\0".encode()
    return [hashlib.sha1(header + data).hexdigest(), hashlib.sha256(data).hexdigest()]


def assemble(inputs):
    imports = f"import {MODULE}\nimport Mathlib\n"
    red_import = "import OMAReductions.R_" + ROOT.replace(".", "_") + "_R1\n"
    headers = [imports, red_import, red_import + "import Mathlib\n"]
    sections = ["Reduction", "FirstChild", "SecondChild"]
    parts = [imports, BANNER]
    for index, (name, prefix, section) in enumerate(zip(PATHS, headers, sections)):
        source = inputs[name].decode()
        if not source.startswith(prefix):
            raise ValueError("Unrecognized import header in " + name)
        body = source[len(prefix):]
        if index:
            old = "theorem OMA.solution :"
            if body.count(old) != 1:
                raise ValueError("Expected one accepted child export in " + name)
            body = body.replace(old, f"theorem OMA.SilvermanReplayH{index} :")
        parts.append(f"section SilvermanReplay{section}\n{body}\nend SilvermanReplay{section}\n")
    parts.append(f"theorem OMA.solution : type_of% @{ROOT} :=\n  {REDUCTION}.main OMA.SilvermanReplayH1 OMA.SilvermanReplayH2\n")
    return "\n".join(parts).encode()


def validate_sources(inputs):
    for name, expected in PINS.items():
        if fingerprint(inputs[name]) != expected:
            raise ValueError("Pinned source mismatch in " + name)
    if assemble(inputs) != inputs["Replay"]:
        raise ValueError("Replay differs from the accepted source bodies")
    if re.search(rb"\b(sorry|admit|axiom|unsafe|native_decide)\b", inputs["Replay"]):
        raise ValueError("A placeholder or unaudited declaration appears in the replay")


def verify(official, formal, packet, out):
    inputs = {name: (official / path).read_bytes() for name, path in PATHS.items()}
    inputs["Formal"] = (formal / "FormalConjectures/Wikipedia/EllipticDivisibilitySequence.lean").read_bytes()
    inputs["Replay"] = (packet / "Replay.lean").read_bytes()
    validate_sources(inputs)
    out.mkdir(parents=True, exist_ok=True)
    report = {"accepted": False, "worker_commit": os.environ["GITHUB_SHA"],
              "upstream_commit": os.environ["UPSTREAM"], "formal_conjectures": os.environ["FORMAL"],
              "mathlib": os.environ["MATHLIB"], "lean_commit": os.environ["LEAN_COMMIT"],
              "workflow": os.environ["GITHUB_RUN_ID"], "attempt": os.environ["GITHUB_RUN_ATTEMPT"],
              "source_git_blob_and_sha256": PINS, "commands": []}

    def save():
        (out / "receipt.json").write_text(json.dumps(report, indent=2) + "\n")

    def run(label, cwd, argv):
        result = subprocess.run(argv, cwd=cwd, capture_output=True)
        for key, data in [("stdout", result.stdout), ("stderr", result.stderr)]:
            (out / f"{label}.{key}").write_bytes(data)
        report["commands"].append(dict(label=label, cwd=str(cwd), argv=argv, exit=result.returncode,
                                       stdout=f"{label}.stdout", stderr=f"{label}.stderr"))
        save()
        sys.stdout.buffer.write(result.stdout)
        sys.stderr.buffer.write(result.stderr)
        result.check_returncode()
        return result.stdout.decode()

    try:
        version = run("version", formal, ["lean", "--version"]).strip()
        if report["lean_commit"] not in version:
            raise ValueError("Compiler does not match the pin")
        report["lean_version"] = version
        target_file = official / ROOT_PATH
        if target_file.exists():
            raise ValueError("A root file already exists at the pinned base")
        target_file.write_bytes(inputs["Replay"])
        run("lint", official, ["python3", "-I", "tools/lint.py", ROOT_PATH, "data/catalog.json"])
        verdict_file = out / "root-verdict.json"
        run("official-check", official, ["bash", "tools/check.sh", ROOT_PATH, str(verdict_file)])
        verdict = json.loads(verdict_file.read_text())
        expected = {"ok": True, "verdict": "accepted", "errors": [], "file": ROOT_PATH,
                    "type": "proof", "theorem": "OMA.solution", "target": "type_of% @" + ROOT,
                    "imports": MODULE, "polarity": "proof"}
        for key, value in expected.items():
            if verdict.get(key) != value:
                raise ValueError(f"Unexpected official verdict field {key}: {verdict.get(key)!r}")
        report["accepted"] = True
        report["verdict_sha256"] = hashlib.sha256(verdict_file.read_bytes()).hexdigest()
    except Exception as error:
        report["error"] = str(error)
        raise
    finally:
        save()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fixtures", type=Path)
    args = parser.parse_args()
    if args.fixtures:
        validate_sources({name: (args.fixtures / (name + ".lean")).read_bytes() for name in PINS})
        print("All five source pins and the original-statement reconstruction match.")
    else:
        workspace = Path(os.environ["GITHUB_WORKSPACE"])
        verify(workspace / "official", workspace / "formal",
               workspace / "evidence" / os.environ["PACKET"], workspace / "results")
