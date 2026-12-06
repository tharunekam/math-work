"""Compile the sparse interval proof against its unmodified registered parent."""
import importlib.util
import json
import os
import re
from pathlib import Path

here = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("records", here.parent / "meissel/check_anchor.py")
records = importlib.util.module_from_spec(spec)
spec.loader.exec_module(records)

modules = [
  {
    "name": "CompactDonor",
    "path": "research/math-fleet/workers/w854/rank/compact/CompactDonor.lean",
    "blob": "deca271935698975e276fa9ddd86b83007caa9fa"
  },
  {
    "name": "PrimeRankInterval",
    "path": "research/math-fleet/workers/w854/rank/sparse/PrimeRankInterval.lean",
    "blob": "a4c419bf7465b26e0acd268325bead17bf242a0c"
  },
  {
    "name": "RelativeWindows",
    "path": "research/math-fleet/workers/w854/rank/sparse/RelativeWindows.lean",
    "blob": "195a93abbfa78426ac1eb835f9d3b6c594a31059"
  },
  {
    "name": "SparseWindowCore",
    "path": "research/math-fleet/workers/w854/rank/sparse/SparseWindowCore.lean",
    "blob": "0140b0d821ef8f9c6dfe819f007a86c9d765ff57"
  },
  {
    "name": "SparseWindowPilot",
    "path": "research/math-fleet/workers/w854/rank/sparse/SparseWindowPilot.lean",
    "blob": "ca45b27a08e21bb218910369de773c2d2560fb7f"
  },
  {
    "name": "Forward",
    "path": "research/math-fleet/workers/w854/lean/Forward.lean",
    "blob": "eab37c378df6351e6637bf374e018dfe8dd2b5f4"
  },
  {
    "name": "Trajectory",
    "path": "research/math-fleet/workers/w854/lean/Trajectory.lean",
    "blob": "c657f0617c6ce575c648af03d9163142b3a37ae8"
  },
  {
    "name": "SmallWheel",
    "path": "research/math-fleet/workers/w854/rank/meissel/SmallWheel.lean",
    "blob": "3e2f40f70414cbc50ad03d7f3ef3e173d3a50c5a"
  },
  {
    "name": "W854ShortPeriod",
    "path": "research/math-fleet/workers/w854/rank/meissel/W854ShortPeriod.lean",
    "blob": "2690702812d958cf7d6a60798e584b0ffc1237a1"
  },
  {
    "name": "W854MeisselBridge",
    "path": "research/math-fleet/workers/w854/rank/meissel/W854MeisselBridge.lean",
    "blob": "8a1d0d30c7b59101f7928367fa0e0fa2658d8679"
  },
  {
    "name": "IndexedPairs",
    "path": "research/math-fleet/workers/w854/rank/meissel/IndexedPairs.lean",
    "blob": "2bfa6656475eb14f829747eec7662b39921833b6"
  },
  {
    "name": "IndexedTable",
    "path": "research/math-fleet/workers/w854/rank/meissel/IndexedTable.lean",
    "blob": "b84b9eddd4ff80263d513d8de4869453034711fb"
  },
  {
    "name": "SharedRanks",
    "path": "research/math-fleet/workers/w854/rank/fixed-cut/SharedRanks.lean",
    "blob": "d052892cb24a168e7727b85d79bc28360e50977c"
  },
  {
    "name": "CompactBands",
    "path": "research/math-fleet/workers/w854/rank/compact/CompactBands.lean",
    "blob": "2faf217f23e489f82d722538f0313250a0b03c51"
  },
  {
    "name": "WideRanks",
    "path": "research/math-fleet/workers/w854/rank/wide/WideRanks.lean",
    "blob": "aa991b12fff547100c375c9029dedbaef4ab6c78"
  },
  {
    "name": "FixedRoughAnchors",
    "path": "research/math-fleet/workers/w854/rank/fixed-cut/FixedRoughAnchors.lean",
    "blob": "7bb46af5d249435bb0ffbeb8c7c923d28aeceb72"
  },
  {
    "name": "FixedAbsoluteAnchors",
    "path": "research/math-fleet/workers/w854/rank/fixed-cut/FixedAbsoluteAnchors.lean",
    "blob": "779b87788c17e1d33cfb211a7a39ba50d4c3677b"
  },
  {
    "name": "SparseAllWindows",
    "path": "research/math-fleet/workers/w854/rank/sparse/SparseAllWindows.lean",
    "blob": "7e7d80fd3ff972ae439f21f23f3f2970475e0574"
  },
  {
    "name": "SparseAllTrajectories",
    "path": "research/math-fleet/workers/w854/rank/sparse/SparseAllTrajectories.lean",
    "blob": "b18590f1f977d55536822ddd3aa5a0cbc0ef9396"
  }
]
sources = {}
passed = {}
assert records.git(records.repo, "rev-parse", "HEAD") == os.environ["GITHUB_SHA"]
assert records.git(records.canon, "rev-parse", "HEAD") == os.environ["BASE"]
assert records.git(records.fac, "rev-parse", "HEAD") == os.environ["FCPIN"]
assert records.git(records.fac / ".lake/packages/mathlib", "rev-parse", "HEAD") == os.environ["MATHPIN"]
for row in modules:
    file = records.repo / row["path"]
    assert records.git(records.repo, "hash-object", file) == row["blob"], row
    sources[row["name"]] = file.read_bytes()

for name, data in sources.items():
    dependencies = set(re.findall(rb"^import (\S+)", data, re.M))
    unmet = [n for n in sources if n.encode() in dependencies and not passed.get(n)]
    if unmet:
        passed[name] = False
        print(f"{name} requires {unmet}", flush=True)
        continue
    candidate = records.fac / (name + ".lean")
    candidate.write_bytes(data)
    output = records.olean_dir / (name + ".olean")
    passed[name] = records.run(name, ["lake", "env", "lean", "-j1", "-M", "5200", "--json",
                                     "-o", str(output), candidate.name], candidate)

records.preserve("sparse-complete", {"pinned_modules": modules, "accepted": passed,
                 "registered_signature": "theorem OMA.solution : OMA.R_OeisA247824_conjecture_2_R2_H2_R1.H1",
                 "sieve_blocks": 314, "anchors": 125, "transitions": 1519})
raise SystemExit(0 if all(passed.values()) else 1)
