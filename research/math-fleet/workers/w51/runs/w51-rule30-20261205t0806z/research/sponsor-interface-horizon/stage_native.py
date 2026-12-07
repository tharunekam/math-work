"""Stage the exact declared dependency closure and replay the finite checks."""
import hashlib
import json
import os
import re
import subprocess
import sys
from pathlib import Path

worker, sponsor, receipt = map(Path, sys.argv[1:])
study = worker / "research/sponsor-interface-horizon"
candidate = study / "candidate"
manifest = json.loads((candidate / "manifest.json").read_bytes())
source = os.environ["GITHUB_SHA"]

def git(directory, *args):
    return subprocess.check_output(["git", *args], cwd=directory, text=True).strip()

def digest(data):
    return hashlib.sha256(data).hexdigest()

assert git(".", "rev-parse", "HEAD") == source
assert git(sponsor, "rev-parse", "HEAD") == "86e18fa1a764f0b208cb6de174422dfcc345dfdd"
folders = [candidate, study, worker / "research/sponsor-clock-population", worker / "research/sponsor-ether-population/candidate",
           worker / "research/sponsor-two-sided", worker / "research/sponsor-ge2",
           worker / "research/sponsor-sparse-ge2", worker / "candidate/seven-history"]
receipt.mkdir(exist_ok=True)
paths = {}
order = []
sponsor_modules = set()

def stage(name):
    if name in order:
        return
    assert re.fullmatch(r"W51[A-Za-z0-9]+", name)
    if name in paths:
        raise ValueError(f"Import cycle at {name}")
    choices = [folder / (name + ".lean") for folder in folders if (folder / (name + ".lean")).is_file()]
    assert choices, name
    path = choices[0]
    data = path.read_bytes()
    blob = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
    assert git(".", "rev-parse", source + ":" + path.as_posix()) == blob, name
    if path.parent == candidate:
        assert digest(data) == manifest["candidate_sources"][path.name], name
    sponsor_modules.update(re.findall(r"^import (Ruliology[.A-Za-z0-9]+)$", data.decode("utf-8"), re.M))
    paths[name] = {"path": path.as_posix(), "git_blob": blob, "sha256": digest(data)}
    for dep in re.findall(r"^import (W51[A-Za-z0-9]+)$", data.decode("utf-8"), re.M):
        stage(dep)
    (receipt / path.name).write_bytes(data)
    order.append(name)

for name in manifest["roots"]:
    stage(name)
assert set(manifest["candidate_sources"]) <= {name + ".lean" for name in order}
(receipt / "source-order.json").write_text(json.dumps({"source": source, "order": order, "sources": paths},
    indent=2) + "\n", encoding="utf-8")
(receipt / "sponsor-modules.json").write_text(json.dumps(sorted(sponsor_modules)) + "\n", encoding="utf-8")
for script, expected, result in [
    ("check_interfaces.mjs", worker / "verification/interface-horizon/sharp-numerical.json", "interfaces-numerical.json"),
    ("check_masked_gap.mjs", worker / "verification/interface-horizon/masked-gap-numerical.json", "masked-gap-numerical.json"),
    ("check_temporal_spatial.mjs", worker / "verification/interface-horizon/ternary-numerical.json", "ternary-numerical.json"),
]:
    run = subprocess.run(["node", str(study / script)], check=True, capture_output=True)
    assert not run.stderr
    observed = json.loads(run.stdout)
    saved = json.loads(expected.read_bytes())
    if isinstance(observed, dict):
        saved = {key: saved[key] for key in observed}
    assert observed == saved
    (receipt / result).write_bytes(run.stdout)
    print(script, digest(run.stdout), flush=True)
