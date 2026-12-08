"""Pin the checked parent tree and the exact worker proof, then restore native Lean."""
from hashlib import sha256
import json
import os
from pathlib import Path
import runpy
import subprocess
import sys

ROOT = Path.cwd()
HARNESS, CANONICAL, FORMAL, RESULT = (ROOT / s for s in ("harness", "canonical", "formal", "result"))
WORKER = "research/math-fleet/workers/w9061606"
PROBLEM = "Erdos1191.erdos_1191.parts.i"
PARENT_ID = PROBLEM + ".R2.H1.R3.H1.R1"
PARENT = f"reductions/{PARENT_ID}.lean"
PROOF = f"proofs/{PARENT_ID}.H1.lean"
TARGET = "OMA.R_Erdos1191_erdos_1191_parts_i_R2_H1_R3_H1_R1.H1"
UPSTREAM = "755ff3f025a719213e19e8e4b0c920e986f2f7bb"
FORK = "8afef55b0ace2769886d542934cc06bd4feaa49a"
PARENT_BLOB = "29828f3ec6d5b1f61ec23e292d7789cc0b8d5a7f"
FC = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
LIB = "0df444a360eaa60ab8c11dca51a86af692955474"
LOADER = "research/math-fleet/workers/w843/late-primes/admissible-components/review/windows/check.py"


def git(directory, *args):
    return subprocess.check_output(["git", "-C", str(directory), *args], text=True).strip()


def save(name, data):
    (RESULT / name).write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")


def prepare_tree():
    worker_sha = os.environ["GITHUB_SHA"]
    assert git(HARNESS, "rev-parse", "HEAD") == worker_sha
    assert git(CANONICAL, "rev-list", "--parents", "-n", "1", "HEAD") == FORK + " " + UPSTREAM
    assert git(CANONICAL, "diff", "--name-status", UPSTREAM, FORK) == "A\t" + PARENT
    assert not git(CANONICAL, "status", "--porcelain")
    assert git(CANONICAL, "rev-parse", "HEAD:" + PARENT) == PARENT_BLOB
    assert git(CANONICAL, "hash-object", PARENT) == PARENT_BLOB
    unchanged = ["tools/check.sh", "tools/lint.py", "data/catalog.json",
                 f"reductions/{PROBLEM}.R2.lean", f"reductions/{PROBLEM}.R2.H1.R3.lean"]
    trusted = {}
    for path in unchanged:
        blob = git(CANONICAL, "rev-parse", UPSTREAM + ":" + path)
        assert git(CANONICAL, "rev-parse", "HEAD:" + path) == git(CANONICAL, "hash-object", path) == blob, path
        trusted[path] = blob
    assert json.loads((CANONICAL / "data/catalog.json").read_bytes())["meta"]["upstreamCommit"] == FC
    evidence_path = WORKER + "/" + PROOF
    blob = git(HARNESS, "rev-parse", "HEAD:" + evidence_path)
    assert git(HARNESS, "hash-object", evidence_path) == blob
    source = (HARNESS / evidence_path).read_bytes()
    target = CANONICAL / PROOF
    target.parent.mkdir(exist_ok=True)
    target.write_bytes(source)
    assert git(CANONICAL, "hash-object", PROOF) == blob
    parent_bytes = (CANONICAL / PARENT).read_bytes()
    (RESULT / target.name).write_bytes(source)
    (RESULT / Path(PARENT).name).write_bytes(parent_bytes)
    save("clean-tree.json", {"worker_commit": worker_sha, "proof_path": evidence_path, "proof_blob": blob,
         "proof_bytes": len(source), "proof_sha256": sha256(source).hexdigest(), "base": UPSTREAM,
         "parent_commit": FORK, "parent_path": PARENT, "parent_blob": PARENT_BLOB,
         "parent_sha256": sha256(parent_bytes).hexdigest(), "trusted_blobs": trusted})
    out = subprocess.run([sys.executable, "-I", "tools/lint.py", PROOF, "data/catalog.json"],
                         cwd=CANONICAL, stdout=subprocess.PIPE, check=False)
    (RESULT / "lint.json").write_bytes(out.stdout)
    lint = json.loads(out.stdout)
    assert out.returncode == 0 and lint["ok"] and lint["type"] == "step" and lint["target"] == TARGET, lint


def prepare_formal():
    assert git(FORMAL, "rev-parse", "HEAD") == FC
    loader_root = ROOT / "native-loader"
    assert git(loader_root, "rev-parse", "HEAD") == "4242bf1879c6f38bc3a3e2f9ce9e295429f1c2cf"
    assert git(loader_root, "hash-object", LOADER) == "8c0b8fb00eb8392100d37c716d3695d96b1bbb6f"
    api = runpy.run_path(str(loader_root / LOADER))
    api["TEMP"].mkdir(exist_ok=True)
    lean = api["toolchain"]()
    os.environ["PATH"] = str(lean.parent) + os.pathsep + os.environ["PATH"]
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    assert "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version and "version 4.33.1" in version
    with (RESULT / "cache.log").open("wb") as out:
        subprocess.run([lean.parent / "lake.exe", "exe", "cache", "get"], cwd=FORMAL,
                       stdout=out, stderr=subprocess.STDOUT, check=True)
    packages = json.loads((FORMAL / "lake-manifest.json").read_bytes())["packages"]
    pins = {p["name"]: p["rev"] for p in packages if p["type"] == "git"}
    for name, rev in pins.items():
        assert git(FORMAL / ".lake/packages" / name, "rev-parse", "HEAD") == rev, name
    assert pins["mathlib"] == LIB
    save("platform.json", {"lean": version, "formal": FC, "packages": pins})
    with Path(os.environ["GITHUB_ENV"]).open("a", encoding="utf-8") as out:
        print("H1_LEAN_BIN=" + str(lean.parent), file=out)


if __name__ == "__main__":
    RESULT.mkdir(exist_ok=True)
    prepare_tree()
    prepare_formal()
