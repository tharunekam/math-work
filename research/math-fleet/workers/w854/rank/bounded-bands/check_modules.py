"""Compile the bounded prime proofs serially with the other original hybrid modules."""
import hashlib
import importlib.util
import json
import os
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
HELPERS = ROOT.parent / "meissel"
spec = importlib.util.spec_from_file_location("anchor", HELPERS / "check_anchor.py")
pilot = importlib.util.module_from_spec(spec)
spec.loader.exec_module(pilot)


def main():
    pilot.results.mkdir(exist_ok=True)
    pilot.olean_dir.mkdir(parents=True, exist_ok=True)
    assert pilot.git(pilot.repo, "rev-parse", "HEAD") == os.environ["GITHUB_SHA"]
    assert pilot.git(pilot.fac, "rev-parse", "HEAD") == os.environ["FCPIN"]
    assert pilot.git(pilot.fac / ".lake/packages/mathlib", "rev-parse", "HEAD") == os.environ["MATHPIN"]
    assert pilot.git(pilot.canon, "rev-parse", "HEAD") == os.environ["BASE"]
    manifest = json.loads((ROOT / "modules.json").read_text())
    ancestor = json.loads((HELPERS / "hybrid-source-map.json").read_text())
    split = pilot.results / "bounded-modules"
    subprocess.run(["node", str(ROOT / "split.mjs"), str(split)], check=True)
    inputs = [(split / (name+".lean"), digest) for name, digest in manifest["bounded_modules"].items()]
    for stem, digest in ancestor["module_source_sha256"].items():
        if stem not in manifest["changed_sources"]:
            inputs.append((ROOT.parent / (stem+".lean"), manifest.get("module_digest_overrides", {}).get(stem, digest)))
    texts = {}
    for path, digest in inputs:
        data = path.read_bytes()
        assert hashlib.sha256(data).hexdigest() == digest, path
        assert path.stem not in texts
        texts[path.stem] = data.decode("utf-8")
    texts["CanonicalHybrid"] += "\n#print axioms OMA.solution\n"
    needs = {n:set(re.findall(r"^import (\S+)",source,re.M)).intersection(texts) for n,source in texts.items()}
    passed = {}
    while len(passed)<len(texts):
        ready = [n for n in texts if n not in passed and needs[n].issubset(passed)]
        if not ready:
            raise RuntimeError("Circular native proof dependency")
        for name in ready:
            passed[name] = (all(passed[n] for n in needs[name]) and pilot.compile_module(name,texts[name]))
    pilot.preserve("bounded-bands-modules",{"modules":passed,"registered":passed["CanonicalHybrid"],
                   "bounded_modules":manifest["bounded_modules"],"candidate":manifest["target_sha256"]})
    return passed["CanonicalHybrid"]


if __name__ == "__main__":
    sys.exit(0 if main() else 1)
