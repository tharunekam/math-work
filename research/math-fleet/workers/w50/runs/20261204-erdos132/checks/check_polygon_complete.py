"""Check each independent Lean module and report the first failing dependencies."""
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys

MODULES = [
    "incidence/IncidenceBudget",
    "incidence/CircleIncidence",
    "lines/CollinearRare",
    "rings/SeparatedCircles",
    "rings/TwoRingGeometry",
    "rings/RegularRingCoordinates",
    "finite/RingPhase",
    "finite/RingCrossCount",
    "rings/RegularRingCross",
    "rings/RingSquaredSpectra",
    "rings/PhysicalChordSpectra",
    "rings/RegularChordAngles",
    "rings/RegularChordRealParts",
    "rings/ChordPhaseCoverage",
    "certificates/polygon/RegularRootParameters",
    "certificates/polygon/RegularRootCovers",
    "rings/RegularChordPhases",
    "rings/RegularChordOrder",
    "rings/PhysicalChordLists",
    "finite/OrderedChordMismatch",
    "finite/CyclicChordRecurrence",
    "rings/RegularChordCounts",
    "rings/RegularOrderedBounds",
    "rings/RingInternalRare",
    "rings/RegularRingDifference",
    "rings/RegularRingNormalization",
    "finite/RingChordSpectrum",
    "finite/RingRarityBudget",
    "rings/RegularRingRarity",
    "finite/RegularRingRotation",
    "rings/RegularRingGeneric",
    "rings/TwoRegularPolygons",
    "certificates/polygon/SmallRingWitnessData",
    "certificates/polygon/SmallRingCatalogue",
    "rings/PolygonFiniteReduction",
    "finite/CyclotomicRadiusWitness",
    "finite/PolygonPolynomial",
    "certificates/polygon/PolygonFieldTable",
    "finite/PolygonResiduePairs",
    "certificates/polygon/SmallRingGrade",
    "certificates/polygon/SmallRingCertified",
    "rings/RingDirectionWeights",
    "rings/ExactRingPairCount",
    "rings/WeightedRingSpectrum",
    "certificates/polygon/RegularRootInjectivity",
    "rings/IndexedRingWeights",
    "rings/RegularChordFibers",
    "certificates/polygon/RegularFoldWeights",
    "rings/RegularChordWeights",
    "rings/WeightedChordRows",
    "rings/WeightedChordWitness",
    "rings/RegularCyclotomicCosine",
    "rings/RegularChordPolynomial",
    "rings/RegularChordExpression",
    "rings/RegularSectorValues",
    "rings/SectorActualBudget",
    "rings/CertifiedSectorWitness",
    "rings/NormalizedDisjointRows",
    "rings/RegularFirstCollision",
    "rings/RegularOverlapCollision",
    "rings/TwoPolygonRare"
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
    from grade_small_polygon_table import main as grade, check
    if grade(packet, results / "strata") != 0:
        return 1
    for name in ("TwoPolygonComplete", "TwoPolygonReceipt"):
        shutil.copyfile(packet / ("rings/" + name + ".lean"), Path(name + ".lean"))
        if not check(name, packet, results):
            return 1
    return 0


if __name__ == "__main__":
    sys.exit(main(Path(sys.argv[1]), Path(sys.argv[2])))
