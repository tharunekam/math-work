"""Check a single submission tree and restore its exact Windows Lean dependencies."""
from hashlib import sha256
import json
import os
from pathlib import Path
import runpy
import subprocess
import sys

root = Path.cwd()
area = Path(__file__).resolve().parent
inputs = json.loads((area / "inputs.json").read_bytes())
canonical, formal, result = (root / name for name in ("canonical", "formal", "result"))
result.mkdir(exist_ok=True)


def git(directory, *args):
    return subprocess.check_output(["git", "-C", str(directory), *args], text=True).strip()


def save(name, data):
    (result / name).write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")


def prepare_tree():
    base = inputs["upstream"]
    target = inputs["proof"]
    assert git(canonical, "rev-parse", "HEAD") == base
    for path, blob in inputs["inputs"].items():
        assert git(canonical, "hash-object", path) == blob, path
        assert git(canonical, "rev-parse", "HEAD:" + path) == blob, path
    assert not git(canonical, "ls-tree", "HEAD", "--", target)
    source = (area.parent / target).read_bytes()
    assert sha256(source).hexdigest() == inputs["candidate"]
    dest = canonical / target
    dest.parent.mkdir(exist_ok=True)
    dest.write_bytes(source)
    assert git(canonical, "hash-object", target) == inputs["blob"]
    git(canonical, "add", "--sparse", "--", target)
    git(canonical, "-c", "user.name=Math Fleet", "-c", "user.email=math-fleet@users.noreply.github.com",
        "commit", "-m", "Erdős 64: bounded graphs with two marked vertices")
    assert git(canonical, "diff", "--name-only", base, "HEAD") == target
    assert not git(canonical, "status", "--porcelain")
    save("clean-tree.json", {"base": base, "commit": git(canonical, "rev-parse", "HEAD"),
                             "tree": git(canonical, "rev-parse", "HEAD^{tree}"), **inputs})
    raw = subprocess.check_output([sys.executable, "-I", "-X", "utf8", "tools/lint.py", target, "data/catalog.json"], cwd=canonical)
    (result / "lint.json").write_bytes(raw)
    assert json.loads(raw)["imports"] == inputs["target_module"]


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
    save("platform.json", {"lean": version, "formal": inputs["formal"], "packages": pins})
    with Path(os.environ["GITHUB_ENV"]).open("a", encoding="utf-8") as out:
        print("GRAPH_LEAN_BIN=" + str(lean.parent), file=out)


if __name__ == "__main__":
    prepare_tree()
    prepare_formal()
