"""Run and record the finite kernel replay or the canonical upstream proof audit."""

import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time
import urllib.request


ROOT = Path.cwd()
WORKER = ROOT / os.environ["WORKER_DIR"]
SAT = WORKER / "sat"
LEAN = WORKER / "lean"
CHECKER = ROOT / "checker"
FORMAL = ROOT / "formal"
EVIDENCE = ROOT / "evidence"
EVIDENCE.mkdir(exist_ok=True)
TARGET = os.environ["TARGET"]
SUBMISSION = Path("proofs") / (TARGET + ".lean")
PARENT = TARGET.rsplit(".", 1)[0]
PREREQUISITE = Path("reductions") / (PARENT + ".lean")
RAW_CNF_SHA = "214ae397567ec0634805796d41541f9f21f11bd4ed034513692685d05617b52a"
CERT_SHA = "a9ff6f92aa1a26b7636089171c8607897b4c4d3c442819ca4461cad64535646f"
PARENT_SHA = "b2ffad0e13cbdfc0b702642ce567ec787e6d714599d1b3fcb9b9a642f313adb1"


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def save(name, obj):
    (EVIDENCE / name).write_text(json.dumps(obj, sort_keys=True, indent=2) + "\n")


def git(where, *args):
    return subprocess.check_output(["git", "-C", str(where), *args], text=True).strip()


def measured(label, command, cwd=None, env=None):
    start = time.monotonic()
    logfile = EVIDENCE / (label + ".log")
    with logfile.open("w") as log:
        proc = subprocess.Popen(
            ["/usr/bin/time", "-l", *map(str, command)], cwd=cwd, env=env,
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
        )
        for line in proc.stdout:
            sys.stdout.write(line)
            sys.stdout.flush()
            log.write(line)
        status = proc.wait()
    output = logfile.read_text()
    rss = re.search(r"(?m)^\s*(\d+)\s+maximum resident set size\s*$", output)
    save(label + "-time.json", {
        "command": list(map(str, command)), "exit_status": status,
        "wall_seconds": round(time.monotonic() - start, 3),
        "maximum_resident_bytes": int(rss[1]) if rss else None,
    })
    if status:
        raise SystemExit(status)
    return output


def bridge():
    upstream = "f214650ff54ec3381ae5051c35b1ad2fdf6460cc"
    url = f"https://raw.githubusercontent.com/lefttosolve2/open-math-agents/{upstream}/{PREREQUISITE}"
    with urllib.request.urlopen(url, timeout=60) as source:
        parent_bytes = source.read()
    if hashlib.sha256(parent_bytes).hexdigest() != PARENT_SHA:
        raise ValueError("The upstream parent does not match the recorded SHA-256")
    parent = parent_bytes.decode()
    start = parent.index("def H1 : Prop :=")
    end = parent.index("\n\n", start)
    declaration = parent[start:end]
    namespace = "OMA.R_" + PARENT.replace(".", "_")
    command = f"import OMAReductions.R_{PARENT.replace('.', '_')}"
    bridge_text = (LEAN / "Bridge.lean").read_text()
    base_text = (LEAN / "Base.lean").read_text()
    resolution = (LEAN / "Resolution.lean").read_text()
    if (not bridge_text.startswith(command + "\n") or
            not base_text.startswith("import Bridge\nimport Resolution\n") or
            not resolution.startswith("import Std\n")):
        raise ValueError("Unexpected development module imports")
    sandbox = EVIDENCE / "FiniteBridgeSmoke.lean"
    sandbox.write_text(
        f'import Std\nnamespace {namespace}\nlocal notation "ℕ" => Nat\n'
        + declaration + f"\nend {namespace}\n"
        + resolution.removeprefix("import Std\n")
        + bridge_text.removeprefix(command + "\n")
        + base_text.removeprefix("import Bridge\nimport Resolution\n")
        + "\n#print axioms OMA.E107FiniteBridge.target_of_normalized_unsat\n"
        + "#print axioms Fleet107.target_of_invalid_base\n"
        + "#eval Fleet107.base.size\n"
    )
    output = measured("bridge", ["lean", "-j1", sandbox])
    if "19658" not in {line.strip() for line in output.splitlines()}:
        raise ValueError("The normalized clause array has an unexpected size")
    axioms = {}
    for name in ["OMA.E107FiniteBridge.target_of_normalized_unsat", "Fleet107.target_of_invalid_base"]:
        matches = re.findall(
            "'" + re.escape(name) + r"' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
            output,
        )
        if len(matches) != 1:
            raise ValueError(f"Missing unique axiom audit for {name}")
        used = {item.strip() for item in matches[0].split(",") if item.strip()}
        if used - {"propext", "Classical.choice", "Quot.sound"}:
            raise ValueError(f"Unexpected axiom dependency for {name}: {used}")
        axioms[name] = sorted(used)
    save("bridge-receipt.json", {
        "worker": git(ROOT / "worker", "rev-parse", "HEAD"), "upstream": upstream,
        "parent_sha256": PARENT_SHA, "sandbox_sha256": digest(sandbox), "clauses_including_sentinel": 19658,
        "bridge_sha256": digest(LEAN / "Bridge.lean"), "base_sha256": digest(LEAN / "Base.lean"), "axioms": axioms,
    })


def prepare_replay():
    subprocess.run([sys.executable, str(SAT / "encode.py"), "15"], check=True)
    raw = SAT / "h1-15.cnf"
    cert = SAT / "h1-15-fixed-small.res.b64"
    if digest(raw) != RAW_CNF_SHA or digest(cert) != CERT_SHA:
        raise ValueError("Original CNF or certificate digest differs from the audited source")
    lines = raw.read_text().splitlines()
    if lines[0] != "p cnf 533 19656" or len(lines) != 19657:
        raise ValueError("Unexpected original DIMACS dimensions")
    normal = EVIDENCE / "fixed.cnf"
    normal.write_text("\n".join(["p cnf 533 19657", *lines[1:], "1 0", ""]))
    save("replay-inputs.json", {
        "source_commit": git(ROOT / "worker", "rev-parse", "HEAD"),
        "unrestricted_cnf": RAW_CNF_SHA, "normalized_cnf": digest(normal),
        "certificate": CERT_SHA, "resolution_source": digest(LEAN / "Resolution.lean"),
        "codec_source": digest(LEAN / "Codec.lean.inc"),
        "generator": digest(LEAN / "replay_test.py"),
    })


def replay(mode):
    generated = Path(os.environ["RUNNER_TEMP"]) / ("Replay-" + mode + ".lean")
    command = [sys.executable, str(LEAN / "replay_test.py"),
               "--cnf", str(EVIDENCE / "fixed.cnf"),
               "--cert", str(SAT / "h1-15-fixed-small.res.b64"),
               "--output", str(generated)]
    if mode == "eval":
        command.append("--eval-only")
    subprocess.run(command, check=True)
    save(mode + "-source.json", {"generated_sha256": digest(generated), "bytes": generated.stat().st_size})
    output = measured(mode, ["lean", generated])
    if "true" not in {line.strip() for line in output.splitlines()}:
        raise ValueError("Lean did not report that it accepted the complete numerical replay")


def prepare_stock():
    formal_rev = git(FORMAL, "rev-parse", "HEAD")
    upstream_rev = json.loads((CHECKER / "data/catalog.json").read_text())["meta"]["upstreamCommit"]
    modules = json.loads((FORMAL / "lake-manifest.json").read_text())["packages"]
    mathlib_rev = next(module["rev"] for module in modules if module["name"] == "mathlib")
    if formal_rev != upstream_rev or formal_rev != os.environ["FORMAL"] or mathlib_rev != os.environ["MATHLIB"]:
        raise ValueError("Upstream dependency pins differ from the downloaded projects")
    if digest(CHECKER / PREREQUISITE) != PARENT_SHA:
        raise ValueError("The upstream reduction has changed")
    proof = WORKER / SUBMISSION
    dest = CHECKER / SUBMISSION
    if dest.exists() and digest(dest) != digest(proof):
        raise ValueError("The canonical path already contains different bytes")
    dest.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(proof, dest)
    git(CHECKER, "add", "--sparse", "--", str(SUBMISSION))
    changes = git(CHECKER, "diff", "--cached", "--name-only").splitlines()
    if changes not in ([], [str(SUBMISSION)]):
        raise ValueError("Unexpected files in staged upstream diff")
    save("stock-inputs.json", {
        "worker": git(ROOT / "worker", "rev-parse", "HEAD"),
        "canonical_main": git(CHECKER, "rev-parse", "HEAD"),
        "formal_conjectures": formal_rev, "mathlib": mathlib_rev,
        "parent_sha256": PARENT_SHA, "proof_sha256": digest(proof),
        "checker_sha256": digest(CHECKER / "tools/check.sh"),
    })
    measured("lint", ["bash", "tools/check.sh", SUBMISSION, EVIDENCE / "lint.json", "--batch-lint-only"], cwd=CHECKER)


def stock():
    verdict_file = EVIDENCE / "stock-verdict.json"
    measured("stock", ["bash", "tools/check.sh", SUBMISSION, verdict_file],
             cwd=CHECKER, env={**os.environ, "OMA_FC": str(FORMAL)})
    verdict = json.loads(verdict_file.read_text())
    target = "OMA.R_" + PARENT.replace(".", "_") + ".H1"
    fields = {"ok": True, "verdict": "accepted", "type": "step",
              "file": str(SUBMISSION), "theorem": "OMA.solution",
              "target": target, "prerequisite": str(PREREQUISITE)}
    for field, expected in fields.items():
        if verdict.get(field) != expected:
            raise ValueError(f"Unexpected stock field {field}: {verdict.get(field)!r}")
    matches = re.findall(
        r"'OMA\.solution' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
        verdict["log"],
    )
    if len(matches) != 1:
        raise ValueError("The upstream axiom audit did not yield a unique theorem-specific report")
    axioms = sorted(name.strip() for name in matches[0].split(",") if name.strip())
    if set(axioms) - {"propext", "Classical.choice", "Quot.sound"}:
        raise ValueError(f"Unexpected axiom dependencies: {axioms}")
    save("stock-receipt.json", {**fields, "axioms": axioms,
         **json.loads((EVIDENCE / "stock-inputs.json").read_text())})


if __name__ == "__main__":
    action, = sys.argv[1:]
    if action in {"eval", "kernel"}:
        replay(action)
    else:
        {"bridge": bridge, "prepare-replay": prepare_replay, "prepare-stock": prepare_stock, "stock": stock}[action]()
