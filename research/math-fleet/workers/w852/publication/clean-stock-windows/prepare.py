"""Check a single submission tree and restore its exact Windows Lean dependencies."""
from hashlib import sha256
import json
import os
from pathlib import Path
import runpy
import subprocess
import tempfile
import sys

root = Path.cwd()
area = Path(__file__).resolve().parent
inputs = json.loads((area / (os.environ["CLEAN_CASE"] + ".json")).read_bytes())
canonical, formal, result = (root / name for name in ("canonical", "formal", "result"))
result.mkdir(exist_ok=True)


def git(directory, *args):
    return subprocess.check_output(["git", "-C", str(directory), *args], text=True).strip()


def save(name, data):
    (result / name).write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")


def prepare_tree():
    head = git(canonical, "rev-parse", "HEAD")
    target = inputs["proof"]
    assert head == inputs["upstream"]
    assert git(canonical, "rev-list", "--parents", "-n", "1", head) == head + " " + inputs["parent"]
    assert git(canonical, "rev-parse", "HEAD^{tree}") == inputs["tree"]
    assert git(canonical, "diff", "--name-status", "HEAD^", "HEAD").splitlines() == inputs["changes"]
    for path in [*inputs["prerequisites"], "tools", "data"]:
        assert git(canonical, "rev-parse", "HEAD:" + path) == git(canonical, "rev-parse", "HEAD^:" + path)
    if "incumbent" in inputs:
        assert git(canonical, "rev-parse", "HEAD^:" + target) == inputs["incumbent"]
        with tempfile.TemporaryDirectory() as tmp:
            previous = Path(tmp) / "incumbent.lean"
            previous.write_bytes(subprocess.check_output(["git", "-C", str(canonical), "show", "HEAD^:" + target]))
            measure = subprocess.check_output([sys.executable, "-I", "tools/prooflen.py", str(previous), target], cwd=canonical, text=True).strip()
        assert measure == f'shorter {inputs["new_length"]} {inputs["old_length"]}', measure
        (result / "measure.txt").write_text(measure + "\n", encoding="utf-8")
    assert not git(canonical, "status", "--porcelain")
    for path, blob in inputs["inputs"].items():
        assert git(canonical, "hash-object", path) == blob, path
        assert git(canonical, "rev-parse", "HEAD^:" + path) == blob, path
        assert git(canonical, "rev-parse", "HEAD:" + path) == blob, path
    source = (canonical / target).read_bytes()
    assert sha256(source).hexdigest() == inputs["candidate"]
    assert git(canonical, "hash-object", target) == inputs["blob"]
    assert git(canonical, "rev-parse", "HEAD:" + target) == inputs["blob"]
    save("clean-tree.json", {**inputs, "proof_bytes": len(source)})
    raw = subprocess.check_output([sys.executable, "-I", "tools/lint.py", target, "data/catalog.json"], cwd=canonical)
    (result / "lint.json").write_bytes(raw)
    lint = json.loads(raw)
    assert lint["ok"] and lint["imports"] == inputs["target_module"] and lint["target"] == inputs["target"]


def prepare_formal():
    assert git(formal, "rev-parse", "HEAD") == inputs["formal"]
    loader = root / "native-loader/research/math-fleet/workers/w843/late-primes/admissible-components/review/windows/check.py"
    assert git(root / "native-loader", "hash-object", str(loader)) == "8c0b8fb00eb8392100d37c716d3695d96b1bbb6f"
    api = runpy.run_path(str(loader))
    api["TEMP"].mkdir(exist_ok=True)
    lean = api["toolchain"]()
    os.environ["PATH"] = str(lean.parent) + os.pathsep + os.environ["PATH"]
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    assert inputs["kernel"] in version and "version 4.33.1" in version
    with (result / "cache.log").open("wb") as out:
        subprocess.run([lean.parent / "lake.exe", "exe", "cache", "get"], cwd=formal,
                       stdout=out, stderr=subprocess.STDOUT, check=True)
    pkgs = json.loads((formal / "lake-manifest.json").read_bytes())["packages"]
    pins = {p["name"]: p["rev"] for p in pkgs if p["type"] == "git"}
    for name, rev in pins.items():
        assert git(formal / ".lake/packages" / name, "rev-parse", "HEAD") == rev, name
    assert pins["mathlib"] == inputs["mathlib"]
    # Build the locked aggregate imports before the stock checker starts its
    # separate prerequisite deadline. The checker still checks the unchanged submission.
    with (result / "formal-prerequisites.log").open("wb") as out:
        subprocess.run([lean.parent / "lake.exe", "build", "+FormalConjecturesForMathlib",
                        "+FormalConjecturesUtil"], cwd=formal, stdout=out,
                       stderr=subprocess.STDOUT, check=True)
    save("platform.json", {"lean": version, "formal": inputs["formal"], "packages": pins})
    with Path(os.environ["GITHUB_ENV"]).open("a", encoding="utf-8") as out:
        print("CLEAN_LEAN_BIN=" + str(lean.parent), file=out)


if __name__ == "__main__":
    prepare_tree()
    prepare_formal()
