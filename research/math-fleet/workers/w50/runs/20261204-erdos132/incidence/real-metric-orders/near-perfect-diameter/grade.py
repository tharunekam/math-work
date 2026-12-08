"""Restore the checked small cases and grade the actual near-perfect matching theorem."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

packet = Path(sys.argv[1]).resolve()
stars = Path(sys.argv[2]).resolve()
build = Path(sys.argv[3]).resolve()
receipts = Path(sys.argv[4]).resolve()
mode = sys.argv[5] if len(sys.argv) == 6 else "all"
if mode not in {"all", "direct"}:
    raise ValueError("unknown grade scope")
receipts.mkdir(parents=True, exist_ok=True)
sys.path.insert(0, str(packet / "certificates"))
from assemble_nine_ten import main as assemble

imports = assemble(packet / "certificates/nine-ten-checked-release.json", build, packet)
env = os.environ.copy()
mathlib = [str(Path(p).resolve()) for p in env["LEAN_PATH"].split(os.pathsep) if p]
env["LEAN_PATH"] = os.pathsep.join([*(str(p) for p in imports), *mathlib])
available = {p.stem for directory in imports for p in directory.glob("*.olean")}
source_dirs = [
    "finite", "six", "seven", "eight", "incidence", "diameter", "lines", "rings",
    "certificates/integration", "incidence/real-metric-orders",
    "incidence/real-metric-orders/near-perfect-diameter",
]
local = {}
for folder in source_dirs:
    for path in (packet / folder).glob("*.lean"):
        local.setdefault(path.stem, []).append(path)
if mode == "all":
    for path in stars.glob("SaturatedStar*.lean"):
        local[path.stem] = [path]
    for name in ("SaturatedStarOrder", "SaturatedStarRanks", "SaturatedStarMidpoints", "SaturatedStarPhysical"):
        if name not in local:
            raise ValueError(f"missing pinned physical source {name}")
# Small-cardinality sources and certificates can use older standalone names.
fallback = {}
for path in packet.rglob("*.lean"):
    fallback.setdefault(path.stem, []).append(path)
upstream = "f4d47a3d6b2669d176ee3e05ba47c4559a953984"
provider_dir = build / "fishburn-provider"
provider_dir.mkdir()
original = provider_dir / "upstream.lean"
published = provider_dir / "ConvexRigidityPublished.lean"
endpoint = f"repos/lefttosolve2/open-math-agents/contents/proofs/erdos-132.R1.H1.R1.H3.lean?ref={upstream}"
with original.open("wb") as destination:
    subprocess.run(["gh", "api", "-H", "Accept: application/vnd.github.raw+json", endpoint], stdout=destination, check=True)
subprocess.run([sys.executable, str(packet / "certificates/near-convex/prepare_provider.py"),
                str(original), str(published)], check=True)
if hashlib.sha256(published.read_bytes()).hexdigest() != "19fed62a92383e535b6237c97ab66aa61ca126197523f29d0040f150317c7c72":
    raise ValueError("canonical Fishburn provider mismatch")
local["ConvexRigidityPublished"] = [published]
ordered = []
visited = set()
visiting = set()

def visit(name):
    if name in visited or name in available or name.startswith(("Mathlib", "Lean", "Std", "Init", "Batteries", "OMAStatements.")):
        return
    if name in visiting:
        raise ValueError(f"cyclic dependency at {name}")
    options = local.get(name) or fallback.get(name) or []
    if len(options) != 1:
        raise ValueError(f"{name}: expected one matching source, found {options}")
    path = options[0]
    visiting.add(name)
    for dep in re.findall(r"^(?:(?:public|private|meta) )*import (?:all )?([A-Za-z][.A-Za-z0-9_]*)\s*$", path.read_text(), re.M):
        visit(dep)
    visiting.remove(name)
    visited.add(name)
    ordered.append((name, path))

targets = {"NearPerfectCapacity", "NearPerfectBudget", "RareDistanceDeletion", "TwoUnmatchedBudget",
           "NearPerfectConcyclic", "NearPerfectConvex", "NearPerfectComplete", "DiameterEndpointThreshold"}
if mode == "all":
    visit("TwoUnmatched")
    visit("ThreeUnmatched")
    visit("ThreeUnmatchedExtremalCore")
    visit("ThreeUnmatchedPinSpokes")
    visit("DiameterStarEnergy")
    visit("AntipodalObserverShell")
    visit("ThreeUnmatchedAntipodalObservers")
    visit("ThreeUnmatchedAntipodalSingle")
    visit("ThreeUnmatchedAntipodalDouble")
    visit("ThreeUnmatchedConcentric")
    visit("ThreeUnmatchedShortRows")
    visit("DiameterStarMirrorRows")
    visit("ThreeUnmatchedTerminalTwins")
    visit("ThreeUnmatchedConcyclicComplete")
    visit("ThreeUnmatchedCircleDensity")
    visit("ThreeUnmatchedConcyclicSixUp")
    visit("ThreeUnmatchedOuterShell")
    targets.update({"NearPerfectGeometry", "NearPerfectCircle", "NearPerfectCenter", "NearPerfectMatching", "TwoUnmatched", "ThreeUnmatched", "DiameterObserverReflection", "DiameterObserverWindows", "DiameterObserverEvenPolygon", "DiameterObserverOddPolygon", "DiameterObserverFootprint", "DiameterObserverSimilarity", "DiameterObserverRegularChart", "ThreeUnmatchedExtremalCore", "ThreeUnmatchedPinSpokes", "DiameterStarEnergy", "AntipodalObserverShell", "ThreeUnmatchedAntipodalObservers", "ThreeUnmatchedAntipodalSingle", "ThreeUnmatchedAntipodalDouble", "ThreeUnmatchedConcentric", "ThreeUnmatchedShortRows", "DiameterStarMirrorRows", "DiameterStarMirrorPhysical", "ThreeUnmatchedTerminalTwins", "ThreeUnmatchedConcyclicComplete", "ThreeUnmatchedCircleDensity", "SixDiameterCircleEquality", "MatchingHoleCount", "FifteenCircleRows", "FifteenCircleSparseHoles", "ScarceTriangleReflection", "DoubleObserverRegularReflection", "ScaleneRegularHoles", "ThreeUnmatchedConcyclicSixUp", "OddFootprintObserverAxis", "OddFootprintObserverUnique", "OddGridPhysicalObserver", "FiveDiameterOddCircleData", "FiveDiameterNonantipodal", "NineCircleShortChord", "ThreeSiteNewCircleColour", "ExtraRadiusReflection", "MissingCircleShortPalette", "ThreeUnmatchedConcyclicFiveUp", "ThreeUnmatchedCoreMoment", "ThreeUnmatchedOuterShell"})
visit("DiameterEndpointThreshold")
if not targets.issubset(set(name for name, _ in ordered)):
    raise ValueError("own declared modules must be graded from the current source tree")
records = []
version = subprocess.check_output(["lean", "--version"], env=env, text=True).strip()
mathlib_sha = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=Path.cwd() / ".lake/packages/mathlib", text=True).strip()
if "4.33.1" not in version or mathlib_sha != "0df444a360eaa60ab8c11dca51a86af692955474":
    raise ValueError((version, mathlib_sha))
for name, path in ordered:
    raw = path.read_bytes()
    sha = hashlib.sha256(raw).hexdigest()
    dest = build / f"{name}.lean"
    dest.write_bytes(raw)
    command = ["lean", "-j1", "-o", f"{name}.olean", dest.name]
    print("+", *command, "sha256", sha, flush=True)
    check = subprocess.run(command, cwd=build, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    log = receipts / f"{name}.log"
    log.write_text(check.stdout)
    print(check.stdout, end="", flush=True)
    records.append(dict(module=name, command=command, source_sha256=sha, exit_status=check.returncode))
    (receipts / "receipt.json").write_text(json.dumps(dict(commit=env["GITHUB_SHA"], lean=version, mathlib=mathlib_sha,
        scope=mode, saturated_star_commit="421003f6443f24b2442f0a5653933256d8d60c60" if mode == "all" else None,
        fishburn_upstream_commit=upstream, modules=records), indent=2) + "\n")
    check.check_returncode()
    subprocess.run(["python3", str(packet / "checks/audit_lean_log.py"), str(dest), str(log)], check=True)
    if name in targets:
        required = re.findall(r"^#print axioms (\S+)", raw.decode(), re.M)
        reports = re.findall(r"^'([^']+)' (?:depends on axioms:|does not depend on any axioms)", check.stdout, re.M)
        if not required or len(required) != len(reports) or any(not any(x == t or x.endswith("."+t) for x in reports) for t in required):
            raise ValueError(f"incomplete declaration audit for {name}")
        if "warning:" in check.stdout:
            raise ValueError(f"warnings in {name}")
        shutil.copyfile(dest, receipts / dest.name)
print("floor_half_matching, two_unmatched_sparse_internal, and matching_covers_all_but_two: all declarations passed", flush=True)
