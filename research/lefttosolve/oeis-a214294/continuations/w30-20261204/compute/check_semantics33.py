"""Compile the conditional side-33 kernel pilot and check 178 transitive axiom reports."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import resource
import time

SOURCE = Path("/evidence/formal/semantics33/Semantics33.lean")
CANONICAL = Path("/pinned/oeis-a214294.lean")
FC = Path("/formal")
OUT = Path("/out")
NAMESPACE = "Packing33Pilot"
NAMES = ["area","exact_fourteen_subpacking","disproof_of_exact_hole_refutation","Primitive.physical","Rup.disproof_of_checked_trace","cutClause_physical","Rup.disproof_of_rules","P00.exclude_of_checked_trace","Rup.sample_input_valid","Rup.sample_input_identity","Rup.checked_p00_step_213590","Rup.p00_step_213590_physical","Rup.HintFree.verified_sound","Rup.HintFree.replays213590","Rup.HintFree.replays209395","Rup.HintFree.replays213735","Rup.HintFree.replays234602","Budget.minimum_at_most_seven","Budget.seven_shape","Budget.complete_cap_split","pointCheck_sound","pointCut_physical","Rup.Watched.verifyFrom_sound","P00.dimacs_place","P00.dimacs_hole","P00.regional_seed","P00.regional_carry","P00.regional_step","P00.regional_overflow","P00.cross_unit","P00.fixed_unit","CapDP.GeometryTransfer.mem_tile_lane","CapDP.GeometryTransfer.hits_core_iff_anchor","CapDP.GeometryTransfer.mem_groups_iff","CapDP.GeometryTransfer.filter_selection","CapDP.GeometryTransfer.fits_pending","CapDP.GeometryTransfer.evaluate_iff_schedule","CapDP.LowerTransfer.run_covers","CapDP.LowerTransfer.run_subset","CapDP.LowerTransfer.joinable_iff_extra","CapDP.LowerTransfer.disjoint_iff_seam","CapDP.LowerTransfer.seam_34","CapDP.LowerTransfer.score_iff_budget","CapDP.LowerTransfer.accepts_run_iff","CapDP.LowerTransfer.independent_floors_exclude","CapDP.LowerTransfer.restrict_by_opposite_floors","Budget.trichotomy_count","Budget.top_count","Budget.bottom_count","Budget.left_count","Budget.right_count","Budget.total_ofHoles","Budget.cap_split_of_holes","Budget.seven_no_cross","P00.Capsule.Rule.physical","P00.Capsule.exclude_of_packet","P00.Capsule.exclude_of_serialized","armOverlap_iff","armClash_off","P00.Capsule.fastValid_sound","CapDP.PhysicalProjection.stamp_tile","CapDP.PhysicalProjection.actual_selection","CapDP.PhysicalProjection.distinct_columns","CapDP.PhysicalProjection.covered_core_iff","CapDP.PhysicalProjection.actual_fit","CapDP.PhysicalProjection.actual_schedule","CapDP.PhysicalProjection.registered_packing_in_transfer","CapDP.InterfaceProjection.emitted_eq_actualMask","CapDP.InterfaceProjection.physical_interface_rows","CapDP.InterfaceProjection.lower_tile_disjoint","CapDP.InterfaceProjection.registered_interface_in_transfer","CapDP.PhysicalProjection.mem_required_iff_not_hole","CapDP.PhysicalProjection.required_eq_hole_complement","Budget.five_type","Budget.six_type_or_double_spine","Budget.representative_six_type","Budget.sixType_symm","Budget.double_spine_replacement","CapDP.BitTransfer.bit_encode","CapDP.BitTransfer.disjoint_iff_zero","CapDP.BitTransfer.enumerate_spec","CapDP.BitTransfer.indexFrom_spec","CapDP.BitTransfer.matching_spec","CapDP.BitTransfer.transitions_spec","CapDP.BitTransfer.three_row_group_control","CapDP.BitTransfer.three_row_transition_control","CapDP.BitFrontier.frontier_iff","CapDP.BitFrontier.path_iff_physical","CapDP.BitFrontier.frontier_singleton_spec","Symmetry.transform_packing","Symmetry.holes_transform","Symmetry.holes_card","Symmetry.family_card","Symmetry.transpose_shape","Symmetry.reflectRow_shape","Symmetry.filtered_holes_card","Symmetry.counts_transpose","Symmetry.counts_reflectRow","Symmetry.normalize_cap","CapDP.LowerBits.encodeState_inj","CapDP.LowerBits.packed_state","CapDP.LowerBits.packed_cost","CapDP.LowerBits.packedEdges_spec","CapDP.LowerBits.expansion_represents","CapDP.LowerBits.compress_refl","CapDP.LowerBits.compress_comp","CapDP.LowerBits.compress_same","CapDP.LowerBits.compress_prepend","CapDP.LowerBits.pushMin_compress","CapDP.LowerBits.fold_compress","CapDP.LowerBits.optimized","CapDP.LowerBits.represented_after_compression","CapDP.LowerBits.sweep_represents","CapDP.LowerBits.packed_join_iff","CapDP.LowerBits.missing_spec","CapDP.LowerBits.total_spec","CapDP.LowerBits.packed_accepts_iff","CapDP.LowerPhysical.absCol_twice","CapDP.LowerPhysical.world_inj","CapDP.LowerPhysical.shape_image","CapDP.LowerPhysical.mem_chart","CapDP.LowerPhysical.chart_tile_image","CapDP.LowerPhysical.legal_col","CapDP.LowerPhysical.chart_legal","CapDP.LowerPhysical.mem_image_world","CapDP.LowerPhysical.chart_packing","CapDP.LowerPhysical.shape_in_upper","CapDP.LowerPhysical.upper_subset","CapDP.LowerPhysical.chart_tile","CapDP.LowerPhysical.chart_covered_image","CapDP.LowerPhysical.actual_chart_disjoint","CapDP.LowerPhysical.registered_split","CapDP.LowerPhysical.normalized_columns","CapDP.LowerPhysical.normalized_coverage","CapDP.LowerPhysical.physical_column","CapDP.LowerPhysical.lag_zero","CapDP.LowerPhysical.lag_succ_one","CapDP.LowerPhysical.lag_succ_two","CapDP.LowerPhysical.grp_in","CapDP.LowerPhysical.group_avoids_pre","CapDP.LowerPhysical.registered_allowed","CapDP.LowerPhysical.registered_next","CapDP.LowerPhysical.registered_charge_rows","CapDP.LowerPhysical.registered_edge","CapDP.LowerPhysical.follow","CapDP.LowerPhysical.registered_half","CapDP.LowerPhysical.group_stops","CapDP.LowerPhysical.covered_by_ages","CapDP.LowerPhysical.endpoint_first","CapDP.LowerPhysical.endpoint_second","CapDP.LowerPhysical.opposite_disjoint","CapDP.LowerPhysical.pre_at","CapDP.LowerPhysical.right_pre16","CapDP.LowerPhysical.right_pre15","CapDP.LowerPhysical.seam_join","CapDP.LowerPhysical.seam_missing","CapDP.LowerPhysical.seam_missing_card","CapDP.LowerPhysical.registered_acceptance","CapDP.LowerPhysical.mem_columnPoints","CapDP.LowerPhysical.lower_columns","CapDP.LowerPhysical.lower_column_count","CapDP.LowerPhysical.holeRows_abs","CapDP.LowerPhysical.cost_absolute","CapDP.LowerPhysical.account","CapDP.LowerPhysical.full_lower_ledger","CapDP.LowerPhysical.top_lower_partition","CapDP.LowerPhysical.registered_lower_budget","CapDP.LowerPhysical.no_row_zero","CapDP.LowerPhysical.no_seam_column","CapDP.LowerPhysical.q3443_axis_restrictions","CapDP.LowerPhysical.registered_cap_remainder","CapDP.LowerPhysical.selected_columns","CapDP.LowerPhysical.cut_ledger","CapDP.LowerPhysical.strict_lower","CapDP.LowerPhysical.registered_clear_edge","CapDP.LowerPhysical.clear_follow","CapDP.LowerPhysical.registered_clear_half","CapDP.LowerPhysical.q3443_lower_pair"]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
LEAN_COMMIT = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
FORMAL_COMMIT = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
STATEMENT_COMMIT = "d61454e96eda304c0866bf78fa53f2c8ba011321"
STATEMENT_BLOB = "8e6f47db25dce111b34a67c5e5c0c7e474202d37"


def qualified(name):
    return name if name.startswith("CapDP.") else NAMESPACE + "." + name


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check_source():
    raw = CANONICAL.read_bytes()
    assert hashlib.sha1(f"blob {len(raw)}\0".encode() + raw).hexdigest() == STATEMENT_BLOB
    assert digest(CANONICAL) == "25bfbaabd622fca54b35b71a17311b81a8c59ce21db9e8dc1223b03ecd8c99f5"
    canonical = raw.decode()
    start = canonical.index("namespace OMA.S_oeis_a214294\n")
    end = canonical.index("/-- The conjecture recorded in A214294:")
    definitions = canonical[start:end]
    target = canonical.split("theorem main : ", 1)[1].split(" := by\n", 1)[0]
    assert target == "∀ n : ℕ, 17 ≤ n → a n = (n ^ 2 - 12) / 5"
    assert all(line.strip() != "sorry" for line in SOURCE.read_text().splitlines())
    return definitions, target


def compile_module(stem, env, canonical=False):
    base = stem.replace("/", "-")
    log = OUT / (base + ".jsonl")
    stderr = OUT / (base + ".stderr")
    command = ["lean", "-j1", "--json", "-DautoImplicit=false", "-DwarningAsError=" + ("false" if canonical else "true"), "-DmaxHeartbeats=50000000", "-DmaxRecDepth=65536",
               "-o", stem + ".olean", stem + ".lean"]
    began = time.monotonic()
    usage_before = resource.getrusage(resource.RUSAGE_CHILDREN)
    with log.open("w") as stdout, stderr.open("w") as err:
        result = subprocess.run(command, cwd=OUT, env=env, stdout=stdout, stderr=err, timeout=180 if canonical else 1800, check=False)
    elapsed = time.monotonic() - began
    usage_after = resource.getrusage(resource.RUSAGE_CHILDREN)
    (OUT / (base + ".command.json")).write_text(json.dumps({
        "command": command, "working_directory": str(OUT), "exit_code": result.returncode,
        "stdout_sha256": digest(log), "stderr_sha256": digest(stderr),
        "wall_seconds": elapsed, "cumulative_child_peak_rss_kib": usage_after.ru_maxrss,
        "child_user_cpu_seconds": usage_after.ru_utime - usage_before.ru_utime,
        "child_system_cpu_seconds": usage_after.ru_stime - usage_before.ru_stime
    }, indent=2) + "\n")
    result.check_returncode()
    messages = [json.loads(line) for line in log.read_text().splitlines() if line.strip()]
    assert all(m.get("severity") != "error" for m in messages)
    warnings = [m for m in messages if m.get("severity") == "warning"]
    if canonical:
        assert len(warnings) == 1 and "sorry" in str(warnings[0].get("data", "")), warnings
    else:
        assert not warnings, warnings
    assert (OUT / (stem + ".olean")).stat().st_size > 0
    return messages


def main():
    OUT.mkdir(exist_ok=True)
    receipt = {"kind": "conditional_kernel_replay_pilot", "target": "oeis-a214294",
               "full_root_accepted": False, "official_tools_check_sh_run": False,
               "finite_215_exclusion_proved": False, "pilot_check_passed": False,
               "p00_terminal_certificate_checked": False, "actual_nonterminal_p00_step": 213590,
               "source_bytes": SOURCE.stat().st_size,
               "source_sha256": digest(SOURCE), "checker_sha256": digest(Path(__file__)),
               "evidence_commit": os.environ["EVIDENCE_COMMIT"], "canonical_commit": STATEMENT_COMMIT,
               "canonical_blob": STATEMENT_BLOB, "formal_commit": FORMAL_COMMIT,
               "mathlib_commit": MATHLIB, "lean_commit": LEAN_COMMIT}
    try:
        definitions, target = check_source()
        receipt["definition_block_sha256"] = hashlib.sha256(definitions.encode()).hexdigest()
        manifest = FC / "lake-manifest.json"
        assert digest(manifest) == "c8ffc0d59f492007162fe54c68396e4b9f2f305fcf69210a7fbaf0b18fcd8cd9"
        packages = json.loads(manifest.read_text())["packages"]
        assert next(p["rev"] for p in packages if p["name"] == "mathlib") == MATHLIB
        assert (FC / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.33.1"
        version = subprocess.check_output(["lean", "--version"], text=True).strip()
        assert "version 4.33.1," in version and "commit " + LEAN_COMMIT + "," in version
        receipt.update(lean_version=version, canonical_target=target)
        shutil.copyfile(SOURCE, OUT / "Semantics33.lean")
        paths = [OUT, FC / ".lake/build/lib/lean"]
        paths += [FC / ".lake/packages" / p["name"] / ".lake/build/lib/lean" for p in packages]
        sentinel = FC / ".lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean"
        assert sentinel.is_file()
        env = dict(os.environ, LEAN_PATH=":".join(map(str, paths)), LEAN_ABORT_ON_PANIC="1")
        (OUT / "OMAStatements").mkdir(exist_ok=True)
        shutil.copyfile(CANONICAL, OUT / "OMAStatements/S_oeis_a214294.lean")
        compile_module("OMAStatements/S_oeis_a214294", env, canonical=True)
        receipt["canonical_olean_sha256"] = digest(OUT / "OMAStatements/S_oeis_a214294.olean")
        compile_module("Semantics33", env)
        audit = OUT / "Semantics33Audit.lean"
        audit.write_text("import Semantics33\nopen Packing33Pilot\n"
                         + "example (cert : ∀ x : Slot → Bool, compatible x → "
                         + "(selectedHoles x).card ≠ 14) : "
                         + "¬ (type_of% @OMA.S_oeis_a214294.main) := "
                         + "disproof_of_exact_hole_refutation cert\n"
                         + "".join("#print axioms " + qualified(name) + "\n" for name in NAMES))
        messages = compile_module("Semantics33Audit", env)
        reports = {}
        for name in NAMES:
            full = qualified(name)
            pattern = re.compile(r"'" + re.escape(full) + r"' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)")
            matched = [m for msg in messages if (m := pattern.fullmatch(str(msg.get("data", "")).strip()))]
            assert len(matched) == 1, full
            axioms = [a.strip() for a in (matched[0].group(1) or "").split(",") if a.strip()]
            assert set(axioms) <= ALLOWED, (full, axioms)
            reports[full] = axioms
        receipt.update(pilot_check_passed=True, axioms=reports, audit_sha256=digest(audit),
                       olean_sha256=digest(OUT / "Semantics33.olean"))
    except Exception as error:
        receipt["error"] = repr(error)
        raise
    finally:
        (OUT / "semantics33-pilot-receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
        print(json.dumps(receipt), flush=True)


if __name__ == "__main__":
    main()
