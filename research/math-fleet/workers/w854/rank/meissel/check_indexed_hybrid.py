"""Check the complete W854 hybrid proof as an explicit graph of pinned Lean modules."""
import concurrent.futures
import hashlib
import importlib.util
import json
import os
import re
import subprocess
import sys
from pathlib import Path

here = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("anchor", here / "check_anchor.py")
checker = importlib.util.module_from_spec(spec)
spec.loader.exec_module(checker)

def main():
    checker.results.mkdir(exist_ok=True)
    checker.olean_dir.mkdir(parents=True, exist_ok=True)
    source_ref = checker.git(checker.repo, "rev-parse", "HEAD")
    assert source_ref == os.environ["GITHUB_SHA"]
    assert checker.git(checker.fac, "rev-parse", "HEAD") == os.environ["FCPIN"]
    assert checker.git(checker.fac / ".lake/packages/mathlib", "rev-parse", "HEAD") == os.environ["MATHPIN"]
    assert checker.git(checker.canon, "rev-parse", "HEAD") == os.environ["BASE"]
    info = json.loads((here / "hybrid-source-map.json").read_text(encoding="utf-8"))
    modules = {}
    for path, digest in info["module_source_sha256"].items():
        file = here.parent / (path + ".lean")
        data = file.read_bytes()
        assert hashlib.sha256(data).hexdigest() == digest, path
        assert checker.git(checker.repo, "rev-parse", source_ref + ":" + file.relative_to(checker.repo).as_posix()) == checker.git(checker.repo, "hash-object", file)
        modules[file.stem] = data.decode("utf-8")
    dependencies = {name: set(re.findall(r"^import (\S+)", src, re.M)).intersection(modules)
                    for name, src in modules.items()}
    checkfile = here / "OeisA247824.conjecture_2.R2.H2.R1.H1.lean"
    assert hashlib.sha256(checkfile.read_bytes()).hexdigest() == info["source_sha256"]
    modules["CanonicalHybrid"] += "\n#print axioms OMA.solution\n"
    passed = {}
    tasks = {}
    with concurrent.futures.ThreadPoolExecutor(max_workers=2) as pool:
        while len(passed) < len(modules):
            for name, needs in dependencies.items():
                if name in passed or name in tasks or not needs.issubset(passed):
                    continue
                if any(not passed[d] for d in needs):
                    passed[name] = False
                elif len(tasks) < 2:
                    tasks[name] = pool.submit(checker.compile_module, name, modules[name])
            if not tasks:
                if len(passed) == len(modules):
                    break
                if any(name not in passed and dependencies[name].issubset(passed) for name in modules):
                    continue
                raise RuntimeError("Cycle in proof graph")
            done, _ = concurrent.futures.wait(tasks.values(), return_when=concurrent.futures.FIRST_COMPLETED)
            for name, future in list(tasks.items()):
                if future in done:
                    passed[name] = future.result()
                    del tasks[name]
    checker.preserve("all-hybrid-modules", {
        "modules": passed, "base": os.environ["BASE"], "source": info["source_sha256"],
        "native_final_theorem_accepted": passed["CanonicalHybrid"],
        "scope": "Complete original four-slope H1, as linked pinned modules. Stock single-file verification is separate."
    })
    return all(passed.values())

if __name__ == "__main__":
    sys.exit(0 if main() else 1)
