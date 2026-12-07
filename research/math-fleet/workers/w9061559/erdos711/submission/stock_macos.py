"""Run the original OMA checker on two hash-pinned Erdős 711 submissions."""
from pathlib import Path
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys

root = Path.cwd()
checker = root / "checker"
evidence = root / "evidence"
src = root / os.environ["WORKER_DIR"] / "kakeya"
problem = "Erdos711.erdos_711.parts.i.R3"
grandparent = "reductions/" + problem + ".lean"
parent = "reductions/" + problem + ".H2.R1.lean"
child = "proofs/" + problem + ".H2.R1.H1.lean"
expected = {
    grandparent: "3c27c5f9d3b74867793a90dbcc6abe1f09735a17844a0ec600a12de432e0775c",
    parent: "549a30f9ac5e993948a94a11ebc0f1b10dc6fe7112821a8d533fa8a1f721435a",
    child: "a8d9adce40b687fe650b5500aaa190a7a2f5a3ad87e65407e42bcaf2ad9271c4",
}
target_root = "OMA.R_Erdos711_erdos_711_parts_i_R3"
submissions = {
    "parent": (parent, "reduction", target_root + "_H2_R1.main", target_root + ".H2", grandparent),
    "child": (child, "step", "OMA.solution", target_root + "_H2_R1.H1", parent),
}


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def git(directory, *args):
    return subprocess.check_output(["git", "-C", str(directory), *args], text=True).strip()


def save(name, value):
    (evidence / name).write_text(json.dumps(value, ensure_ascii=False, indent=2) + "\n")


def stage(path):
    source = src / Path(path).name
    dest = checker / path
    if digest(source) != expected[path]:
        raise ValueError("Worker bytes changed: " + path)
    if git(checker, "ls-tree", "HEAD", "--", path) and digest(dest) != expected[path]:
        raise ValueError("Canonical path has different bytes: " + path)
    dest.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(source, dest)
    shutil.copyfile(dest, evidence / dest.name)
    git(checker, "add", "--sparse", "--", path)
    changes = git(checker, "diff", "--cached", "--name-only").splitlines()
    if changes not in ([], [path]):
        raise ValueError("Unexpected submission diff: " + str(changes))


def prepare():
    evidence.mkdir(exist_ok=True)
    original = git(checker, "rev-parse", "HEAD")
    git(checker, "switch", "-c", "local-erdos711-stock")
    formal_pin = git(root / "formal", "rev-parse", "HEAD")
    catalog_pin = json.loads((checker / "data/catalog.json").read_text())["meta"]["upstreamCommit"]
    packages = json.loads((root / "formal/lake-manifest.json").read_text())["packages"]
    mathlib_pin = next(p["rev"] for p in packages if p["name"] == "mathlib")
    if formal_pin != os.environ["FORMAL"] or formal_pin != catalog_pin or mathlib_pin != os.environ["MATHLIB"]:
        raise ValueError("Formal-conjectures or Mathlib differs from the upstream pin")
    if digest(checker / grandparent) != expected[grandparent]:
        raise ValueError("Canonical grandparent changed")
    landed = bool(git(checker, "ls-tree", "HEAD", "--", parent))
    save("inputs.json", {"canonical_main": original, "source_commit": git(root / "worker", "rev-parse", "HEAD"),
                         "formal_commit": formal_pin, "mathlib_commit": mathlib_pin,
                         "canonical_parent_present": landed, "sha256": expected,
                         "checker_sha256": digest(checker / "tools/check.sh")})
    stage(parent)
    subprocess.run(["bash", "tools/check.sh", parent, str(evidence / "parent-lint.json"),
                    "--batch-lint-only"], cwd=checker, check=True)


def check(label):
    path, kind, theorem, target, prerequisite = submissions[label]
    if label == "child":
        parent_receipt = json.loads((evidence / "parent-verdict.json").read_text())
        if parent_receipt.get("verdict") != "accepted":
            raise ValueError("Parent has no accepted stock verdict in this run")
        if git(checker, "diff", "--cached", "--name-only"):
            git(checker, "-c", "user.name=OMA local preflight", "-c", "user.email=preflight@localhost",
                "commit", "-m", "Exact locally accepted 711 prerequisite for the Hall step")
        stage(path)
    for file in (prerequisite, path):
        if digest(checker / file) != expected[file]:
            raise ValueError("Checker inputs changed: " + file)
    out = evidence / (label + "-verdict.json")
    command = ["bash", "tools/check.sh", path, str(out)]
    env = dict(os.environ, OMA_FC=str(root / "formal"))
    with (evidence / (label + "-stock.log")).open("wb") as log:
        subprocess.run(command, cwd=checker, env=env, stdout=log, stderr=subprocess.STDOUT, check=True)
    verdict = json.loads(out.read_text())
    required = {"ok": True, "verdict": "accepted", "file": path, "type": kind, "theorem": theorem,
                "target": target, "prerequisite": prerequisite}
    if any(verdict.get(k) != v for k, v in required.items()):
        raise ValueError("Unexpected stock verdict: " + str(verdict))
    pattern = (r"'" + re.escape(theorem) +
               r"' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)")
    groups = re.findall(pattern, verdict["log"])
    if len(groups) != 1:
        raise ValueError("No unique theorem-specific axiom report: " + verdict["log"])
    axioms = sorted(a.strip() for a in groups[0].split(",") if a.strip())
    if not set(axioms) <= {"Classical.choice", "propext", "Quot.sound"}:
        raise ValueError("Unexpected axioms: " + str(axioms))
    save(label + "-receipt.json", {**json.loads((evidence / "inputs.json").read_text()), **required,
        "command": command, "toolchain": (evidence / "toolchain.txt").read_text().strip(), "axioms": axioms})
    print(f"{path}: accepted; axioms {axioms}")


if __name__ == "__main__":
    if sys.argv[1:] == ["prepare"]:
        prepare()
    elif len(sys.argv) == 2 and sys.argv[1] in submissions:
        check(sys.argv[1])
    else:
        raise SystemExit("Use prepare, parent, or child")
