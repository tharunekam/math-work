"""Check the W390 quantitative removal overlay using an existing pinned Lake checkout."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

FORMAL = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
LEAN = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
BASE = "7a88319f04364e0fb7c045c2177fa82cd7b84a62a22bf8c6c58901c21db1363b"
PATCHED = "0b2c40b573a30c5913bca63e245a0a1198061397c0def41743baea82f4ba58f9"
BOUNDED = "W390Bounded.lean"
ROOT = "W390DensityGap.lean"
ACCEPTED_H1 = "W390AcceptedRestricted.lean"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def git(directory, *args):
    return subprocess.check_output(["git", "-C", str(directory), *args])


def put_json(path, data):
    path.write_text(json.dumps(data, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")


def link_directory(source, target):
    if os.name == "nt":
        script = ("$ErrorActionPreference='Stop'; "
                  "New-Item -ItemType Junction -Path $env:W390_LINK -Target $env:W390_TARGET | Out-Null")
        subprocess.run(["powershell.exe", "-NoProfile", "-NonInteractive", "-Command", script],
                       env={**os.environ, "W390_LINK": str(target), "W390_TARGET": str(source)}, check=True)
    else:
        target.symlink_to(source, target_is_directory=True)


def lake_shadow(formal, shadow, files):
    shadow.mkdir()
    # Mirror the tracked project plus its already restored build. Generated Lean
    # sources, warm file, object cache, and audits have private writable paths.
    for raw in git(formal, "ls-tree", "-z", "--name-only", "HEAD").split(b"\0"):
        if not raw:
            continue
        name = os.fsdecode(raw)
        src = formal / name
        if src.is_dir():
            link_directory(src, shadow / name)
        else:
            shutil.copy2(src, shadow / name)
    git_dir = git(formal, "rev-parse", "--absolute-git-dir").decode("utf-8").strip()
    (shadow / ".git").write_text(f"gitdir: {git_dir}\n", encoding="utf-8")
    link_directory(formal / ".lake", shadow / ".lake")
    cache = formal / "W390Objects"
    if (cache / "records.json").is_file():
        objects = shadow / "W390Objects"
        objects.mkdir()
        shutil.copy2(cache / "records.json", objects / "records.json")
        for file in files:
            obj = cache / Path(file).with_suffix(".olean")
            if obj.is_file():
                shutil.copy2(obj, objects / obj.name)


def stage(source, variant, stage_dir):
    stage_dir.mkdir()
    base_audits = json.loads((source / "helpers.json").read_bytes())
    overrides = json.loads((variant / "overlay-audits.json").read_bytes())
    require(BOUNDED in overrides and ROOT in overrides, "missing variant audit declarations")
    require(set(base_audits[BOUNDED]) <= set(overrides[BOUNDED]), "registered bounded audits omitted")
    require("W390Approximation.approximation_of_landmark_parameters" in overrides[BOUNDED],
            "parameterized bounded theorem omitted")
    audits = {**base_audits, **overrides}
    bounded = stage_dir / BOUNDED
    require(sha(source / BOUNDED) == BASE, "registered W390Bounded has changed")
    shutil.copy2(source / BOUNDED, bounded)
    git(stage_dir, "init", "--quiet")
    patch = str(variant / "bounded-parameters.patch")
    git(stage_dir, "apply", "--check", patch)
    git(stage_dir, "apply", patch)
    require(sha(bounded) == PATCHED, "overlay patch did not reconstruct the reviewed source")
    # Reverse the import substitution and restore H1's registered export.
    # The resulting bytes must be the independently accepted submission.
    sibling = (source / ACCEPTED_H1).read_bytes()
    first = b"import FormalConjecturesForMathlib.Combinatorics.Hypergraph.Finite\n"
    require(sibling.startswith(first), "unexpected H1 reuse header")
    parent = b"R_Erdos500_erdos_500_variants_turan_conjecture_R1_H2_R1"
    original = (b"import OMAReductions." + parent + b"\n" + sibling[len(first):]
                + b"\ntheorem OMA.solution : OMA." + parent + b".H1 :=\n"
                + b"  W251Canonical.restricted_tetrahedron\n")
    require(hashlib.sha256(original).hexdigest() ==
            "07459738c04cb71f2500af139f7ef940f3f1ec6acf4c69d26845725ab31da9f0",
            "H1 mathematical source differs from its stock-accepted sibling")
    found = {}
    def visit(file):
        if file in found:
            return
        require(re.fullmatch(r"W390[A-Za-z0-9]+\.lean", file) and file in audits,
                f"unknown local dependency {file}")
        names = audits[file]
        require(isinstance(names, list) and names and len(set(names)) == len(names)
                and all(isinstance(n, str) and re.fullmatch(r"[A-Za-z0-9_.]+", n) for n in names),
                f"invalid audit names for {file}")
        output = stage_dir / file
        if file != BOUNDED:
            local = variant / file
            require(local.is_file() == (file in overrides), f"variant source/audit mismatch for {file}")
            shutil.copy2(local if file in overrides else source / file, output)
        found[file] = names
        for line in output.read_text(encoding="utf-8").splitlines():
            if line.lstrip().startswith("import W390"):
                require(re.fullmatch(r"import W390[A-Za-z0-9]+", line), f"unsupported local import in {file}")
                visit(line[7:] + ".lean")
    visit(ROOT)
    require(set(overrides) <= found.keys(), "an audit override lies outside the root import closure")
    put_json(stage_dir / "helpers.json", found)
    return found


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path, help="worker's registered H2 source directory")
    parser.add_argument("result", type=Path, help="separate output directory for research receipts")
    parser.add_argument("revision", help="immutable math-work evidence checkout SHA")
    parser.add_argument("--formal", type=Path, default=Path.cwd(), help="existing pinned Formal Conjectures checkout")
    args = parser.parse_args()
    source, results, formal = (p.resolve() for p in (args.source, args.result, args.formal))
    variant = source / "quantitative"
    require(git(source, "rev-parse", "HEAD").decode().strip() == args.revision, "worker revision mismatch")
    for repo, pin in [(formal, FORMAL), (formal / ".lake/packages/mathlib", MATHLIB)]:
        require(git(repo, "rev-parse", "HEAD").decode().strip() == pin, f"checkout mismatch for {repo}")
    results.mkdir(parents=True, exist_ok=True)
    receipt = results / "helper-receipt.json"
    receipt.unlink(missing_ok=True)
    with tempfile.TemporaryDirectory(prefix="w390-quant-", dir=formal.parent) as tmp:
        staging, shadow = Path(tmp) / "source", Path(tmp) / "formal"
        files = stage(source, variant, staging)
        hashes = {name: sha(staging / name) for name in files}
        put_json(results / "overlay-manifest.json", {"root": ROOT, "worker": args.revision,
                 "formal": FORMAL, "mathlib": MATHLIB, "base_sha256": BASE, "patched_sha256": PATCHED,
                 "patch_sha256": sha(variant / "bounded-parameters.patch"),
                 "checker_sha256": sha(source / "check_batch.py"), "audits": files, "sources": hashes})
        lake_shadow(formal, shadow, files)
        subprocess.run([sys.executable, "-I", "-X", "utf8", str(source / "check_batch.py"),
                        str(staging), str(results), args.revision], cwd=shadow,
                       env={**os.environ, "FORMAL": FORMAL, "MATHLIB": MATHLIB}, check=True)
        report = json.loads(receipt.read_bytes())
        require(report["commit"] == args.revision and report["scope"] == "all"
                and report["formal_conjectures"] == FORMAL and report["mathlib"] == MATHLIB
                and report["lean"]["exit"] == 0 and LEAN in report["lean"]["output"],
                "research receipt provenance mismatch")
        require(set(report["files"]) == files.keys()
                and all(report["files"][f]["sha256"] == hashes[f] for f in files), "receipt source mismatch")
        require(report["passed"] is True and all(report["files"][f]["passed"] is True for f in files),
                "research closure has compiler or axiom-audit failures")


if __name__ == "__main__":
    main()
