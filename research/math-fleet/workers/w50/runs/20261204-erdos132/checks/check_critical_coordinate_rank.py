"""Check each independent Lean module and report the first failing dependencies."""
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys

MODULES = [
    "finite/CriticalRankArithmetic",
    "finite/CircumcenterFieldLinear",
    "finite/CircumcenterPeeling",
    "finite/PopularCenterBudget",
    "incidence/IncidenceBudget",
    "incidence/CircleIncidence",
    "lines/CollinearRare",
    "rings/SeparatedCircles",
    "rings/TwoRingGeometry",
    "incidence/PinnedIncidences",
    "incidence/PopularCircumcenters",
    "incidence/CircumcenterReconstruction",
    "finite/PlanarGram",
    "incidence/CircumcenterField",
    "incidence/SubfieldCenters",
    "incidence/DistanceFieldGenerators",
    "finite/GeneratedSubfieldRank",
    "incidence/CircumcenterTranscendence",
    "incidence/DistanceSpectrumDimension",
    "incidence/TwoAnchorAlgebraic",
    "incidence/DistanceAlgebraicDimension",
    "finite/ScarceColourCover",
    "finite/RareGraphTuran",
    "finite/PaletteGraph",
    "finite/IndependentDistanceClique",
    "incidence/SingleDistanceCodegrees",
    "finite/IndependentPaletteDeficit",
    "incidence/IndependentDistanceRank",
    "finite/CapCubeArithmetic",
    "incidence/SingleDistanceCube",
    "incidence/CriticalCoordinateRank"
]


def digest(path):
    with path.open("rb") as handle:
        return hashlib.file_digest(handle, "sha256").hexdigest()


def main(packet, results):
    packet = packet.resolve()
    results = results.resolve()
    results.mkdir(parents=True, exist_ok=True)
    statuses = {}
    records = []
    for layout in MODULES:
        name = layout.rsplit("/", 1)[-1]
        path = Path(name + ".lean")
        shutil.copyfile(packet / (layout + ".lean"), path)
        source = path.read_text()
        deps = re.findall(r"^import ([A-Za-z][.A-Za-z0-9_]*)\s*$", source, re.MULTILINE)
        blocked = [module for module in deps if module in statuses and statuses[module] != "checked"]
        record = {"module": name, "source": layout + ".lean", "sha256": digest(path)}
        if blocked:
            print(f"{name} skipped after a failed local dependency: {', '.join(blocked)}", flush=True)
            statuses[name] = "blocked"
            record["blocked_by"] = blocked
        else:
            command = ["lean", "-j1", "-o", name + ".olean", str(path)]
            log = results / (name + ".log")
            print(f"::group::{name}\n+ {' '.join(command)}\nSHA256 {digest(path)}", flush=True)
            with log.open("w") as handle:
                checked = subprocess.run(command, stdout=handle, stderr=subprocess.STDOUT)
            print(log.read_text(), end="", flush=True)
            record["command"] = command
            record["exit"] = checked.returncode
            audit = subprocess.run([sys.executable, str(packet / "checks/audit_lean_log.py"), str(path), str(log)])
            record["axiom_audit_exit"] = audit.returncode
            statuses[name] = "checked" if checked.returncode == 0 and audit.returncode == 0 else "failed"
            if statuses[name] == "checked":
                record["object_sha256"] = digest(Path(name + ".olean"))
            print(f"Lean exit {checked.returncode}, audit exit {audit.returncode}\n::endgroup::", flush=True)
        records.append({**record, "status": statuses[name]})
    (results / "module-checks.json").write_text(json.dumps(records, indent=2) + "\n")
    if set(statuses.values()) != {"checked"}:
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main(Path(sys.argv[1]), Path(sys.argv[2])))
