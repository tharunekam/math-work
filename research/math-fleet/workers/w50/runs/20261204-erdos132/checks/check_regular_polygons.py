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
    "finite/RingRarityBudget",
    "finite/RingChordSpectrum",
    "rings/RegularRingNormalization",
    "rings/RegularRingRarity",
    "finite/RegularRingRotation",
    "rings/RegularRingGeneric",
    "rings/RingInternalRare",
    "rings/RingSquaredSpectra",
    "rings/RegularRingDifference",
    "rings/RegularChordAngles",
    "rings/RegularChordOrder",
    "rings/RegularChordCounts",
    "rings/RegularChordRealParts",
    "certificates/polygon/RegularRootParameters",
    "certificates/polygon/RegularRootCovers",
    "rings/PhysicalChordSpectra",
    "rings/PhysicalChordLists",
    "rings/ChordPhaseCoverage",
    "rings/RegularChordPhases",
    "finite/OrderedChordMismatch",
    "finite/CyclicChordRecurrence",
    "rings/RegularOrderedBounds",
    "rings/TwoRegularPolygons"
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
    source = Path("TwoPolygonsIsolated.lean")
    source.write_text("""import TwoRegularPolygons
namespace Erdos132.TwoPolygonsIsolated
open Erdos132.RegularRingCoordinates (polygon)
open OMA.S_erdos_132 (rareDistances)
theorem exact_bound {n m : ℕ} [NeZero n] [NeZero m] (c a b : ℂ)
    (ha : a ≠ 0) (hb : b ≠ 0) (radii : ‖a‖ ≠ ‖b‖) :
    n+m ≤ 20*(rareDistances (polygon n c a ha ∪ polygon m c b hb)).card+30 :=
  Erdos132.TwoRegularPolygons.all_orders c a b ha hb radii
theorem exact_divergence (k : ℕ) {n m : ℕ} [NeZero n] [NeZero m] (c a b : ℂ)
    (ha : a ≠ 0) (hb : b ≠ 0) (radii : ‖a‖ ≠ ‖b‖) (large : 20*k+30 ≤ n+m) :
    k ≤ (rareDistances (polygon n c a ha ∪ polygon m c b hb)).card :=
  Erdos132.TwoRegularPolygons.divergence k c a b ha hb radii large
end Erdos132.TwoPolygonsIsolated
#print axioms Erdos132.TwoPolygonsIsolated.exact_bound
#print axioms Erdos132.TwoPolygonsIsolated.exact_divergence
""")
    log = results / "TwoPolygonsIsolated.log"
    command = ["lean", "-j1", "-o", "TwoPolygonsIsolated.olean", str(source)]
    print("+", *command, flush=True)
    with log.open("w") as handle:
        isolated = subprocess.run(command, stdout=handle, stderr=subprocess.STDOUT)
    print(log.read_text(), end="", flush=True)
    isolated.check_returncode()
    subprocess.run([sys.executable, str(packet / "checks/audit_lean_log.py"), str(source), str(log)], check=True)
    shutil.copyfile(source, results / source.name)
    return 0


if __name__ == "__main__":
    sys.exit(main(Path(sys.argv[1]), Path(sys.argv[2])))
