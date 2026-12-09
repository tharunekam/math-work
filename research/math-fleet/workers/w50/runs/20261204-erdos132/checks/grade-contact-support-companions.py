"""Compile W50 contact and finite-support companions against the pinned Mathlib."""

import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

packet, formal, destination = [Path(arg).resolve() for arg in sys.argv[1:]]
destination.mkdir(parents=True, exist_ok=True)
(destination / "sources").mkdir(exist_ok=True)
modules = {
    "finite/DomainTrace.lean": [
        "fits_pin",
        "sound",
        "excludes",
        "join_branch",
        "join_restriction"
    ],
    "finite/PlanarGram.lean": [
        "sqDist_pos",
        "sqDist_coords",
        "gram_eq_zero"
    ],
    "geometry/nineteen-nine/TrapezoidProduct.lean": [
        "gram_factor",
        "squared_product",
        "product",
        "partner_order"
    ],
    "geometry/nineteen-nine/TrapezoidPartners.lean": [
        "antitone_reversal",
        "positive_product_reversal",
        "product_pair_positions",
        "family_positions"
    ],
    "geometry/nineteen-nine/TrapezoidSupport.lean": [
        "witness",
        "refine_subset",
        "fits_refine",
        "empty_excludes"
    ],
    "geometry/nineteen-nine/CircleCapOrder.lean": [
        "cap_farthest_endpoint",
        "long_pair_short_third_impossible"
    ],
    "geometry/nineteen-nine/CapChordObstruction.lean": [
        "opposite_sides_impossible"
    ],
    "geometry/nineteen-nine/MinimumNeighborUniqueness.lean": [
        "projection_threshold",
        "nearby_points_close",
        "minimum_neighbor_unique"
    ],
    "geometry/nineteen-nine/FourPointNonacute.lean": [
        "nonacute_triangle",
        "four_point_spoke_sum",
        "maximal_triple_spoke_sum"
    ],
    "geometry/nineteen-nine/ContactMinimumSingleton.lean": [
        "cone_component_bounds",
        "cone_dot_lower",
        "diameter_mate_impossible",
        "shared_contact_close",
        "small_gap_of_three_matching",
        "excludes_additional_old_minimum"
    ]
}
allowed = {"propext", "Classical.choice", "Quot.sound"}


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def git_head(path):
    return subprocess.check_output(["git", "-C", str(path), "rev-parse", "HEAD"], text=True).strip()


manifest = formal / "lake-manifest.json"
assert digest(manifest) == "c8ffc0d59f492007162fe54c68396e4b9f2f305fcf69210a7fbaf0b18fcd8cd9"
assert git_head(formal) == "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
assert git_head(packet) == os.environ["GITHUB_SHA"]
pins = {p["name"]: p["rev"] for p in json.loads(manifest.read_text())["packages"]}
for name, rev in pins.items():
    assert git_head(formal / ".lake" / "packages" / name) == rev
version = subprocess.check_output(["lean", "--version"], encoding="utf-8").strip()
assert "4.33.1" in version and "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version
receipt = {"worker_commit": git_head(packet), "formal_commit": git_head(formal), "pins": pins,
           "lean_version": version, "run_id": os.environ["GITHUB_RUN_ID"], "modules": {}}
check_env = os.environ.copy()
search_paths = [formal, formal / ".lake" / "build" / "lib" / "lean"]
search_paths.extend(sorted((formal / ".lake" / "packages").glob("*/.lake/build/lib/lean")))
check_env["LEAN_PATH"] = os.pathsep.join(str(path) for path in search_paths)
receipt["lean_path"] = check_env["LEAN_PATH"]
for rel, proofs in modules.items():
    source = packet / rel
    local = formal / source.name
    shutil.copyfile(source, local)
    shutil.copyfile(source, destination / "sources" / source.name)
    obj = formal / (source.stem + ".olean")
    products = [formal / (source.stem + suffix)
                for suffix in (".olean", ".olean.private", ".olean.server", ".ir")]
    for product in products:
        product.unlink(missing_ok=True)
    cmd = ["lean", "-j1", "-s65536", "-DwarningAsError=true", "-o", str(obj), source.name]
    check = subprocess.run(cmd, cwd=formal, env=check_env,
                           stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    for product in products:
        if product.is_file():
            shutil.copyfile(product, destination / product.name)
    output = check.stdout.decode("utf-8", errors="replace")
    (destination / (source.stem + ".log")).write_bytes(check.stdout)
    print(" ".join(cmd), flush=True)
    print(output, flush=True)
    groups = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", output)
    found = {a.strip() for g in groups for a in g.split(",") if a.strip()}
    expected = ["Erdos132." + source.stem + "." + proof for proof in proofs]
    passed = (check.returncode == 0 and obj.is_file() and found <= allowed
              and "sorryAx" not in output and all(name in output for name in expected))
    receipt["modules"][source.stem] = {"source": rel, "sha256": digest(local), "command": cmd,
        "exit_status": check.returncode, "declarations": expected, "axioms": sorted(found),
        "object_sha256": digest(obj) if obj.is_file() else None, "passed": passed}
    (destination / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
print("NATIVE_CONTACT_RECEIPT " + json.dumps(receipt, sort_keys=True), flush=True)
sys.exit(0 if all(m["passed"] for m in receipt["modules"].values()) else 1)
