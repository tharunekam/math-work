"""Compile each independent W50 real-plane companion against the same pinned Mathlib."""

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
modules = {
    "finite/DomainTrace.lean": ["fits_pin","sound","excludes","join_branch","join_restriction"],
    "finite/DomainSupport.lean": ["Table.project_survives","Table.refine_subset","Table.fits_refine","Table.empty_excludes","reject_sound","restrict_sound","excludes"],
    "geometry/ConvexRankGeometry.lean": ["circle_from_three","swapped_spokes_circle","opposite_sides","positive_cut","squared_chord_half_angle","positive_chord_half_angle","circle_ptolemy"],
    "geometry/CongruentFrameRanks.lean": ["frame_identity","equal_two_pin_projection","equal_oriented_side","transfer_edge","rotation_preserves_radius","rotation_center"],
    "geometry/HullCircles.lean": ["two_circles_one_side","segment_strict"],
    "geometry/CyclicDiagonal.lean": ["chord_law","half_angle_ptolemy","ratio_from_cosines","physical_ratio","diagonal_comparison"],
    "finite/PlanarGram.lean": ["sqDist_pos", "sqDist_coords", "gram_eq_zero"],
    "certificates/ten-residual-spectra/outsiders/lean/ScaledTrilateration.lean": ["three_measured","scaled_spoke","map_spoke"],
    "geometry/nineteen-nine/ObserverProfile.lean": ["unique","card_le","nine_core_bound"],
    "geometry/nineteen-nine/TrapezoidProduct.lean": ["gram_factor","squared_product","product","partner_order"],
    "finite/MixedGram.lean": ["entry_coords", "minor_zero", "excludes_nonzero_identity"],
    "geometry/nineteen-nine/Leaf198SixPoint.lean": ["gram_identity", "forced_equality", "impossible"],
    "geometry/nineteen-nine/MinimumRankSeparation.lean": ["normalized_three_diameters", "center_gap", "equal_chords", "ptolemy_gap", "ptolemy_separation", "general_ptolemy_gap", "general_ptolemy_separation"],
    "geometry/nineteen-nine/CommonMateGap.lean": ["height_bound", "ordinary_gap", "squared_gap"],
    "geometry/nineteen-nine/CircleCapOrder.lean": ["cap_farthest_endpoint", "long_pair_short_third_impossible"],
    "geometry/nineteen-nine/FivePointGap.lean": ["ordered_centers", "third_contact_short_impossible", "third_contact_diameter", "no_third_contact", "third_contact_with_short_side", "no_third_contact_with_short_side", "three_contact_half_plane", "cone_contact_short", "cone_weights_gt_one", "cone_contact_strict", "diameter_chord_ordered_centers", "no_third_contact_from_diameter_chord"],
    "geometry/nineteen-nine/ThreeContactGeometry.lean": ["half_plane_middle","unit_three_middle","middle_chords_shorter","short_side_unit_impossible","middle_has_no_diameter_mate","three_contacts_impossible","three_set_contacts_impossible","diameter_contacts_card_le_two"],
    "geometry/nineteen-nine/GoldenLens.lean": ["lens_of_disks","active_caps","same_cap","opposite_caps","close_diameter_mate", "corner_gap_contradiction"],
    "geometry/nineteen-nine/LargeDiameterGap.lean": ["golden_path","short_lens","equality_midpoint","unique_leaf","three_disk_box","antipodal_sum","lens_spoke_identity","small_pair","fiber_card","extremal_four_spokes","tight_lens_rare"],
    "geometry/nineteen-nine/InducedPartners.lean": ["four_cross_sum", "three_common", "rigid_cross", "two_partner_gap", "acute_spokes", "square_location", "pocket_short", "incompatible_tips", "triangle_leaf_height", "triangle_leaf_pair"],
    "geometry/nineteen-nine/TwoContactUniqueness.lean": ["contact_chord_sum","common_contact_cases","diameter_bound","diameter_pair_cases","endpoint_card_le_two","observer_unique"],
    "geometry/nineteen-nine/ThreeMatchingSpokeGap.lean": ["quadrant_determinant_bound", "upper_half_plane_gap", "three_directions_gap"],
    "geometry/nineteen-nine/ThreeMatchingGeometry.lean": ["four_cross_dot_bound", "direction_norm", "directions_dot", "three_segments_edge_gap"],
    "geometry/nineteen-nine/HalfLens.lean": ["cartesian", "same_side_short", "opposite_sides", "cut_counts"],
    "certificates/ten-core-nine/TwoCircleRecovery.lean": ["three_equal_or_two_outside", "circle_coordinates", "signed_radical", "norm_pos"],
    "certificates/eight-core-nine/AxialObservers.lean": ["four_spoke_moment", "fourth_spoke_equation", "at_most_two_fourth_spokes", "at_most_two", "line_sum"],
    "certificates/eight-core-nine/InducedPalette.lean": ["fourteen_at_nineteen", "fourteen_of_nine", "sixteen_of_eleven", "eleven_at_nineteen", "sixteen_at_nineteen", "outside_palette", "cover_lower", "eight_at_nineteen", "twelve_at_nineteen"],
    "geometry/nineteen-nine/CycleTurns.lean": ["turn_not_cube", "mixed_turns_impossible"],
    "geometry/nineteen-nine/DoubleNormalGap.lean": ["strict_above_gap", "diameter_witness", "equality_right_triangle"],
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
sys.exit(0 if all(m["passed"] for m in receipt["modules"].values()) else 1)
