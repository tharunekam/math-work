"""Compile representative fixed-cut witnesses at the official Linux-compatible Lean pins on Windows."""
import hashlib
import importlib.util
import json
import os
from pathlib import Path

here = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("anchor", here.parent / "meissel" / "check_anchor.py")
checker = importlib.util.module_from_spec(spec)
spec.loader.exec_module(checker)

def main():
    checker.results.mkdir(exist_ok=True)
    checker.olean_dir.mkdir(parents=True, exist_ok=True)
    for repo, variable in [(checker.repo,"GITHUB_SHA"),(checker.fac,"FCPIN"),
                           (checker.fac/".lake/packages/mathlib","MATHPIN"),(checker.canon,"BASE")]:
        if checker.git(repo,"rev-parse","HEAD") != os.environ[variable]:
            raise ValueError("Unexpected repository revision: "+variable)
    manifest = json.loads((here/"control-map.json").read_text(encoding="utf-8"))
    names = {row["name"] for row in manifest["modules"]}
    completed = {}
    for row in manifest["modules"]:
        name = row["name"]
        if any(completed.get(dep) is not True for dep in row["imports"] if dep in names):
            completed[name] = False
            continue
        data = (checker.repo / row["path"]).read_bytes()
        if hashlib.sha256(data).hexdigest() != row["sha256"]:
            raise ValueError("Source digest mismatch for "+name)
        source = checker.fac / (name+".lean")
        source.write_bytes(data)
        target = checker.olean_dir / (name+".olean")
        completed[name] = checker.run(name, ["lake","env","lean","-j1","-M","5200","--json",
                                             "-o",str(target),source.name], source)
    checker.preserve("fixed-cut-controls", {"modules":completed,"manifest":manifest})
    return all(completed.values())

if __name__ == "__main__":
    raise SystemExit(0 if main() else 1)
