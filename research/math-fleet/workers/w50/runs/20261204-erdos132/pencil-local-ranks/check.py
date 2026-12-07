from __future__ import annotations

import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import sys

root = Path.cwd()
evidence = (root.parent / "evidence" / "research/math-fleet/workers/w50/runs/20261204-erdos132/").resolve()
upstream = root.parent / "upstream"
sources = [
    ("OMAStatements/S_erdos_132", upstream / "statements/erdos-132.lean"),
    ("OMAReductions/R_erdos_132_R2", upstream / "reductions/erdos-132.R2.lean"),
    ("OMAReductions/R_erdos_132_R3", upstream / "reductions/erdos-132.R3.lean"),
    ("OMAReductions/R_erdos_132_R3_H2_R1", upstream / "reductions/erdos-132.R3.H2.R1.lean"),
    ("Ranking", evidence / "pencils/Ranking.lean"),
    ("DiskBoundaryOrder", evidence / "pencil-deletion/DiskBoundaryOrder.lean"),
]
for name in ["FiniteSweepBudget", "TightCircleSides", "SweepNormal", "OrderedLineSweep",
             "SharpCircleExceptions", "ChargedCircleShell", "UpperCircleExcess",
             "CyclicGapBlocks", "CyclicArcRanks"]:
    sources.append((name, evidence / "pencil-arcs" / (name + ".lean")))
sources.append(("UpperRankNonleaves", evidence / "pencil-upper-degrees/UpperRankNonleaves.lean"))
sources.append(("LocalPinnedIncidence", evidence / "pencil-local-ranks/LocalPinnedIncidence.lean"))
for folder, names in [
    ("pencils", ["Geometry", "PencilResearchSupport", "PencilLinear", "PencilLongBudget"]),
    ("pencil-rank", ["PencilRankBudget", "PencilLongObstruction"]),
    ("pencil-followup", ["PencilSublinearSpectrum", "PencilPinnedObstruction", "PencilExposedSites"]),
    ("pencil-deletion", ["RobustPencilIncidence", "RobustPencilEdges", "ExposedPeelVertex"]),
    ("pencil-shallow", ["PencilShallowExposure"]),
    ("pencil-arcs", ["ArcCommonSupport", "ArcShallowVertex"]),
]:
    for name in names:
        sources.append((name, evidence / folder / (name + ".lean")))
module_names = {name.replace("/", ".") for name, _ in sources}
failed = set()
env = os.environ.copy()
env["LEAN_PATH"] = str(root) + os.pathsep + env.get("LEAN_PATH", "")
for name, source in sources:
    target = root / (name + ".lean")
    target.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(source, target)
    content = target.read_bytes()
    direct = {line.strip().split()[1] for line in content.decode("utf8").splitlines()
              if line.startswith("import ")} & module_names
    blocked = direct & failed
    if blocked:
        print(f"BLOCKED {name} by {sorted(blocked)}", flush=True)
        failed.add(name.replace("/", "."))
        continue
    print(f"SOURCE {name}: SHA256 {hashlib.sha256(content).hexdigest()}", flush=True)
    cmd = ["lean", "-j1", "-o", name + ".olean", name + ".lean"]
    print("COMMAND", " ".join(cmd), flush=True)
    run = subprocess.run(cmd, env=env, capture_output=True)
    output = run.stdout + run.stderr
    sys.stdout.buffer.write(output)
    sys.stdout.flush()
    print(f"EXIT {name}: {run.returncode}", flush=True)
    if run.returncode or b"sorryAx" in output and name != "OMAStatements/S_erdos_132":
        failed.add(name.replace("/", "."))
print(f"FAILED_OR_BLOCKED {sorted(failed)}", flush=True)
sys.exit(bool(failed))
