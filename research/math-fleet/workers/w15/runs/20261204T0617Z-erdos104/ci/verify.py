#!/usr/bin/env python3
"""Serial research-helper verification; this is not the official target checker."""
from __future__ import annotations

import argparse
import datetime
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import signal
import subprocess
import sys
import time
import uuid

REPOSITORY = "tharunekam/math-work"
BRANCH = "research/math-fleet/w15"
RUN_PATH = "research/math-fleet/workers/w15/runs/20261204T0617Z-erdos104"
FC_COMMIT = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MATHLIB_COMMIT = "0df444a360eaa60ab8c11dca51a86af692955474"
LEAN_TOOLCHAIN = "leanprover/lean4:v4.33.1"
LEAN_VERSION = "4.33.1"
LEAN_COMMIT = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
INSTALLER_SHA256 = "a620ff1641616222c8d37c54845492004bb84d6877cdbc944dd65c1aa685bf53"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
DECLARATIONS = {
    "DirectionBudget.lean": [
        "W15DirectionBudget.radial_incidence_sum_le",
        "W15DirectionBudget.radial_direction_budget",
        "W15DirectionBudget.three_mul_card_le_point_direction_budget",
    ],
    "CountsFromDirections.lean": [
        "Erdos104Research.quadratic_budget_of_direction_budgets",
        "Erdos104Research.square_budget_of_quadratic_budget",
        "Erdos104Research.square_budget_of_direction_budgets",
        "Erdos104Research.multiplier_bound_of_square_budget",
        "Erdos104Research.isLittleO_sq_of_square_budget",
        "Erdos104Research.isLittleO_sq_of_direction_budgets",
    ],
    "PairSumRigidity.lean": [
        "Erdos104Research.unit_pair_sum_rigidity_of_ne",
        "Erdos104Research.unit_pair_sum_rigidity",
        "Erdos104Research.covered_unit_pairs_card_le_twice_card",
        "Erdos104Research.direction_card_mul_sub_two_le_twice_card",
    ],
    "PinAnnuli.lean": [
        "W15PinAnnuli.perpendicular_pin_relation",
        "W15PinAnnuli.relation_upper_bounds",
        "W15PinAnnuli.fixed_point_le_max",
        "W15PinAnnuli.one_third_deficit_le_fixed_point",
        "W15PinAnnuli.deficit_pos",
        "W15PinAnnuli.separated_window_contact",
        "W15PinAnnuli.quarter_deficit_window_contact",
    ],
    "PinWindowCounting.lean": [
        "W15PinWindowCounting.card_le_of_window_charge",
        "W15PinWindowCounting.card_le_of_disjoint_windows",
        "W15PinWindowCounting.card_le_two_mul_card_of_disjoint_windows",
        "W15PinWindowCounting.card_le_of_colored_windows",
        "W15PinWindowCounting.card_le_four_mul_of_two_mul_colors",
    ],
}


DECLARATIONS["DenseDirectionObstruction.lean"] = [
    "Erdos104Research.direction_count_lower_of_dense_circles",
    "Erdos104Research.covered_pair_density_obstruction",
    "Erdos104Research.size_bound_of_dense_circles_and_pair_coverage",
]
DECLARATIONS["PinAssociator.lean"] = [
    "W15PinAssociator.scaled_pin_equation_identity",
    "W15PinAssociator.associator_certificate",
    "W15PinAssociator.associator_obstruction",
    "W15PinAssociator.no_nondegenerate_associative_pattern",
]
DECLARATIONS["StructuredFamilies.lean"] = (
    DECLARATIONS["DirectionBudget.lean"]
    + DECLARATIONS["PairSumRigidity.lean"]
    + DECLARATIONS["CountsFromDirections.lean"]
    + [
        "Erdos104Research.real_direction_square_bound_of_nat_pair_budget",
        "Erdos104Research.structured_family_card_square_le",
        "Erdos104Research.structured_families_isLittleO_sq",
    ]
)
DECLARATIONS["SeparatedPins.lean"] = (
    DECLARATIONS["PinAnnuli.lean"]
    + DECLARATIONS["PinWindowCounting.lean"]
    + [
        "W15SeparatedPins.dist_sq_coordinates",
        "W15SeparatedPins.blue_contact_equation",
        "W15SeparatedPins.pin_contact_equation",
        "W15SeparatedPins.pin_ne_blue",
        "W15SeparatedPins.center_mem_dual",
        "W15SeparatedPins.third_unit_circle_eq_or_eq",
        "W15SeparatedPins.fixed_pin_blue_multiplicity",
        "W15SeparatedPins.exists_blue_in_window",
        "W15SeparatedPins.separated_pin_circle_count",
    ]
)


DECLARATIONS["DensityPreservingBins.lean"] = [
    "W15DensityPreservingBins.good_filter_card_lower",
    "W15DensityPreservingBins.good_subfamily_sum_lower",
    "W15DensityPreservingBins.exists_dense_bin_subfamily",
]
DECLARATIONS["ColoredPins.lean"] = DECLARATIONS["SeparatedPins.lean"] + [
    "W15ColoredPins.colored_pin_circle_count",
    "W15ColoredPins.factor_four_colored_pin_circle_count",
    "W15ColoredPins.exists_deficit_bin",
    "W15ColoredPins.deficitBin_spec",
    "W15ColoredPins.same_parity_bin_gap",
    "W15ColoredPins.exists_bounded_bin_ranks",
    "W15ColoredPins.bin_rank_pin_circle_count",
    "W15ColoredPins.binned_pin_circle_count",
]
DECLARATIONS["SinglePin.lean"] = DECLARATIONS["SeparatedPins.lean"] + [
    "W15SinglePin.fixed_pin_circle_count",
]


DECLARATIONS["PinCircleInjective.lean"] = DECLARATIONS["SeparatedPins.lean"] + [
    "W15PinCircleInjective.high_pin_eq_of_common_circle",
    "W15PinCircleInjective.circle_projection_injOn",
    "W15PinCircleInjective.card_image_circles",
]


DECLARATIONS["CoverageCounterexample.lean"] = DECLARATIONS["PairSumRigidity.lean"] + [
    "CoverageCounterexample.vec_eq_iff",
    "CoverageCounterexample.vec_sub",
    "CoverageCounterexample.vec_norm_sq",
    "CoverageCounterexample.six_directions_card",
    "CoverageCounterexample.six_directions_unit",
    "CoverageCounterexample.six_directions_no_translate",
    "CoverageCounterexample.sample_points_card",
    "CoverageCounterexample.sample_centers_card",
    "CoverageCounterexample.sample_displacement_equalities",
    "CoverageCounterexample.sample_three_contacts",
    "CoverageCounterexample.sample_points_no_translate"
]
DECLARATIONS["PinConcentration.lean"] = (
    DECLARATIONS["ColoredPins.lean"]
    + ["W15SinglePin.fixed_pin_circle_count"]
    + DECLARATIONS["DensityPreservingBins.lean"]
    + [
    "W15PinConcentration.inDeficitBin_unique",
    "W15PinConcentration.inDeficitBin_iff_deficitBin_eq",
    "W15PinConcentration.exists_largest_occupied_bin",
    "W15PinConcentration.sum_pin_weights_eq_filter_card",
    "W15PinConcentration.exists_pin_subfamily_bin_budget",
    "W15PinConcentration.exists_dense_actual_deficit_bin"
]
)


DECLARATIONS["PointDeletionStability.lean"] = [
    "Erdos104Deletion.three_centres",
    "Erdos104Deletion.pair_finite",
    "Erdos104Deletion.centres_finite",
    "Erdos104Deletion.mem_richCenters",
    "Erdos104Deletion.unitCircleCount_eq_richCenters_card",
    "Erdos104Deletion.pair_cap",
    "Erdos104Deletion.point_star_cap",
    "Erdos104Deletion.unitCircleCount_le_of_subset",
    "Erdos104Deletion.unitCircleCount_isLittleO_sq_of_subset"
]


DECLARATIONS["TangentRatio.lean"] = [
    "W15TangentRatio.determinant_eq_zero_of_local_product",
    "W15TangentRatio.partial_product_eq_zero_at_zero",
    "W15TangentRatio.moving_factor_partials",
    "W15TangentRatio.moving_simple_factor_no_local_product",
    "W15TangentRatio.slanted_simple_factor_no_local_product"
]


DECLARATIONS["CubicJetStress.lean"] = [
    "CubicJetStress.thirteen_row_stress",
    "CubicJetStress.radical_residual_gt",
    "CubicJetStress.weighted_scaled_radial_eq",
    "CubicJetStress.weighted_scaled_radial_pos",
    "CubicJetStress.no_scaled_radial_solution"
]


DECLARATIONS["CubicProjectiveClosure.lean"] = [
    "CubicProjectiveClosure.intersectJoins_incident",
    "CubicProjectiveClosure.pointFive_eq",
    "CubicProjectiveClosure.pointNegTwo_on_line",
    "CubicProjectiveClosure.omitted_determinant"
]


DECLARATIONS["GridMetricSecondDifference.lean"] = [
    "GridMetricSecondDifference.affine_fraction_difference",
    "GridMetricSecondDifference.three_cell_second_difference",
    "GridMetricSecondDifference.three_cell_second_difference_ne",
]


DECLARATIONS["GridMetricMoment.lean"] = [
    "GridMetricMoment.second_moment_factor",
    "GridMetricMoment.second_moment_ne",
]


DECLARATIONS["BooleanGridObstruction.lean"] = [
    "BooleanGridObstruction.four_cells_force_repeat",
    "BooleanGridObstruction.no_injective_core"
]

DECLARATIONS["LatinLineFibres.lean"] = [
    "Erdos104LatinLines.mixed_line_fibres"
]

DECLARATIONS["SplitNodalHalfAngle.lean"] = [
    "SplitNodalHalfAngle.halfAngleDeterminant",
    "SplitNodalHalfAngle.halfAngleDot",
    "SplitNodalHalfAngle.normalDeterminant",
    "SplitNodalHalfAngle.positiveNormalDeterminant",
    "SplitNodalHalfAngle.supportPolynomial"
]

DECLARATIONS["GridCubicPropagation.lean"] = [
    "GridCubicPropagation.grow",
    "GridCubicPropagation.nine_mark_propagation"
]


DECLARATIONS["IntegralGramShell.lean"] = [
    "IntegralGramShell.gramDeterminant",
    "IntegralGramShell.equalRadiusChord",
    "IntegralGramShell.centerShell",
    "IntegralGramShell.normalizedShell",
    "IntegralGramShell.discriminantShell",
    "IntegralGramShell.displacementNorm"
]


DECLARATIONS["SquareLatticeUnitRadius.lean"] = [
    "SquareLatticeUnitRadius.squared_chord_cases",
    "SquareLatticeUnitRadius.one_missing_neighbor",
]


DECLARATIONS["EqualCircleCenters.lean"] = [
    "EqualCircleCenters.centeredAlternative",
    "EqualCircleCenters.centerSum",
]


def utc_now():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def write_json(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=2, ensure_ascii=False) + "\n")


def stripped_lean(source):
    """Remove nested comments and string literals before checking hole tokens."""
    out, i, depth = [], 0, 0
    while i < len(source):
        if depth:
            if source.startswith("/-", i):
                depth += 1
                i += 2
            elif source.startswith("-/", i):
                depth -= 1
                i += 2
            else:
                out.append("\n" if source[i] == "\n" else " ")
                i += 1
        elif source.startswith("/-", i):
            depth = 1
            out.append(" ")
            i += 2
        elif source.startswith("--", i):
            end = source.find("\n", i)
            i = len(source) if end == -1 else end
        elif source[i] == '"':
            out.append(" ")
            i += 1
            while i < len(source):
                if source[i] == "\\":
                    i += 2
                elif source[i] == '"':
                    i += 1
                    break
                else:
                    out.append("\n" if source[i] == "\n" else " ")
                    i += 1
        else:
            out.append(source[i])
            i += 1
    return "".join(out)


def manifest_for(run):
    helpers = []
    for name, declarations in DECLARATIONS.items():
        content = (run / name).read_bytes()
        text = content.decode("utf-8")
        declared = re.findall(r"(?m)^\s*theorem\s+([A-Za-z_][A-Za-z0-9_']*)", stripped_lean(text))
        expected = [name.rsplit(".", 1)[1] for name in declarations]
        if sorted(declared) != sorted(expected):
            raise ValueError(f"{name}: theorem inventory changed; review DECLARATIONS before refreshing")
        helpers.append({
            "path": name,
            "sha256": sha256(content),
            "bytes": len(content),
            "declarations": declarations,
        })
    return {**manifest_metadata(), "helpers": helpers}


def manifest_metadata():
    return {
        "schema_version": 1,
        "purpose": "research_helper_verification_only",
        "repository": REPOSITORY,
        "branch": BRANCH,
        "run_path": RUN_PATH,
        "excluded_full_target": "Erdos104.lean",
        "formal_conjectures_commit": FC_COMMIT,
        "mathlib_commit": MATHLIB_COMMIT,
        "lean_toolchain": LEAN_TOOLCHAIN,
        "lean_version": LEAN_VERSION,
        "lean_commit": LEAN_COMMIT,
        "installer_path": "ci/runtime/elan-init.sh",
        "installer_sha256": INSTALLER_SHA256,
        "allowed_axioms": sorted(ALLOWED_AXIOMS),
    }


def audit_payload(source, declarations):
    prefix = source if source.endswith("\n") else source + "\n"
    prefix += "\n"
    nonce = "W15_RESEARCH_AUDIT_" + uuid.uuid4().hex
    marker_line = prefix.count("\n") + 1
    payload = prefix + '#print "' + nonce + '"\n'
    report_lines = {}
    for name in declarations:
        report_lines[name] = payload.count("\n") + 1
        payload += "#print axioms _root_." + name + "\n"
    return payload.encode("utf-8"), nonce, marker_line, report_lines


def audit_stdout(stdout, nonce, marker_line, report_lines):
    messages = []
    unstructured = []
    for line in stdout.splitlines():
        try:
            item = json.loads(line)
        except (ValueError, TypeError):
            if line.strip():
                unstructured.append(line)
            continue
        if isinstance(item, dict):
            messages.append(item)
    errors = [m for m in messages if m.get("severity") == "error"]

    def at(message, line):
        pos = message.get("pos", {})
        return (
            message.get("fileName") == "<stdin>"
            and message.get("severity") == "information"
            and not message.get("caption")
            and pos.get("line") == line
            and pos.get("column") == 0
            and isinstance(message.get("data"), str)
        )

    markers = [i for i, m in enumerate(messages) if at(m, marker_line) and m["data"] == nonce]
    issues = []
    axioms = {}
    if len(markers) != 1:
        issues.append("The exact appended audit marker was not reported once.")
    else:
        after = messages[markers[0] + 1:]
        for name, line in report_lines.items():
            reports = [m["data"].strip() for m in after if at(m, line)]
            if len(reports) != 1:
                issues.append(f"{name}: expected exactly one report at appended line {line}")
                continue
            report = reports[0]
            if report == f"'{name}' does not depend on any axioms":
                axioms[name] = []
                continue
            match = re.fullmatch(
                re.escape("'" + name + "'") + r" depends on axioms: \[([^\]]*)\]", report
            )
            if match is None:
                issues.append(f"{name}: unrecognized axiom report")
                continue
            found = [s.strip() for s in match.group(1).split(",") if s.strip()]
            axioms[name] = found
            if set(found) - ALLOWED_AXIOMS:
                issues.append(f"{name}: forbidden axioms {sorted(set(found) - ALLOWED_AXIOMS)}")
    if errors:
        issues.append(f"Lean reported {len(errors)} compiler error diagnostic(s).")
    return {
        "passed": not issues and len(axioms) == len(report_lines),
        "axioms": axioms,
        "issues": issues,
        "compiler_errors": errors,
        "unstructured_stdout": unstructured,
    }


class Recorder:
    def __init__(self, results):
        self.root = results
        self.root.mkdir(parents=True, exist_ok=True)
        self.commands = []

    def run(self, label, argv, cwd, env, timeout, stdin=None):
        folder = self.root / "commands" / label
        folder.mkdir(parents=True, exist_ok=True)
        started = time.monotonic()
        receipt = {
            "argv": [str(x) for x in argv],
            "cwd": str(cwd),
            "timeout_seconds": timeout,
            "started_at": utc_now(),
            "stdin_sha256": sha256(stdin) if stdin is not None else None,
            "environment": {key: env[key] for key in
                ["ELAN_HOME", "LEAN_NUM_THREADS", "XDG_CACHE_HOME"] if key in env},
        }
        print(f"{label}: starting", flush=True)
        with (folder / "stdout.log").open("wb") as stdout, (folder / "stderr.log").open("wb") as stderr:
            try:
                process = subprocess.Popen(
                    receipt["argv"], cwd=cwd, env=env,
                    stdin=subprocess.PIPE if stdin is not None else subprocess.DEVNULL,
                    stdout=stdout, stderr=stderr, start_new_session=True,
                )
                receipt["pid"] = process.pid
                try:
                    process.communicate(input=stdin, timeout=timeout)
                    receipt["exit_code"] = process.returncode
                    receipt["timed_out"] = False
                except subprocess.TimeoutExpired:
                    receipt["timed_out"] = True
                    try:
                        os.killpg(process.pid, signal.SIGTERM)
                    except ProcessLookupError:
                        pass
                    try:
                        process.communicate(timeout=5)
                    except subprocess.TimeoutExpired:
                        try:
                            os.killpg(process.pid, signal.SIGKILL)
                        except ProcessLookupError:
                            pass
                        process.communicate()
                    receipt["exit_code"] = 124
                    receipt["process_returncode_after_timeout"] = process.returncode
            except OSError as error:
                receipt["exit_code"] = 127
                receipt["timed_out"] = False
                receipt["launch_error"] = str(error)
        receipt["completed_at"] = utc_now()
        receipt["elapsed_seconds"] = time.monotonic() - started
        for stream in ("stdout", "stderr"):
            path = folder / f"{stream}.log"
            receipt[f"{stream}_sha256"] = sha256(path.read_bytes())
            receipt[f"{stream}_path"] = path.relative_to(self.root).as_posix()
        write_json(folder / "receipt.json", receipt)
        self.commands.append({"label": label, **receipt})
        write_json(self.root / "commands.json", self.commands)
        print(f"{label}: exit={receipt['exit_code']} elapsed={receipt['elapsed_seconds']:.2f}s", flush=True)
        return receipt

    def stdout(self, receipt):
        return (self.root / receipt["stdout_path"]).read_text(errors="replace")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--evidence", type=Path, required=True)
    parser.add_argument("--formal", type=Path, required=True)
    parser.add_argument("--results", type=Path, required=True)
    args = parser.parse_args()
    evidence, formal, results = (p.resolve() for p in (args.evidence, args.formal, args.results))
    run = evidence / RUN_PATH
    recorder = Recorder(results)
    env = os.environ.copy()
    report = {
        "purpose": "research_helper_verification_only",
        "official_checker_run": False,
        "full_target_proved": False,
        "started_at": utc_now(),
        "python": sys.version,
        "platform": platform.platform(),
        "cpu_count": os.cpu_count(),
        "github": {key: env.get(key) for key in [
            "GITHUB_REPOSITORY", "GITHUB_REF", "GITHUB_SHA", "GITHUB_RUN_ID",
            "GITHUB_RUN_ATTEMPT", "GITHUB_SERVER_URL", "GITHUB_WORKFLOW", "GITHUB_JOB",
        ]},
        "setup_issues": [],
        "helpers": [],
    }
    write_json(results / "summary.json", report)
    problems = report["setup_issues"]
    can_compile = True
    snapshots = {}
    try:
        manifest_bytes = (run / "ci/manifest.json").read_bytes()
        manifest = json.loads(manifest_bytes)
        (results / "manifest.json").write_bytes(manifest_bytes)
        report["manifest_sha256"] = sha256(manifest_bytes)
        metadata = {key: value for key, value in manifest.items() if key != "helpers"}
        if metadata != manifest_metadata():
            problems.append("The manifest runtime or scope contract differs from the reviewed constants.")
            can_compile = False
        for entry in manifest.get("helpers", []):
            if entry.get("path") not in DECLARATIONS:
                raise ValueError("Manifest contains an unapproved helper path.")
        if [e.get("path") for e in manifest.get("helpers", [])] != list(DECLARATIONS):
            raise ValueError("Manifest must contain exactly the listed approved source files in serial order.")
    except (OSError, ValueError, TypeError, KeyError) as error:
        problems.append(f"Manifest preflight: {error}")
        manifest = {"helpers": [{"path": n, "declarations": ds} for n, ds in DECLARATIONS.items()]}
        can_compile = False

    for entry in manifest["helpers"]:
        name = entry["path"]
        item = {"path": name, "declarations": DECLARATIONS[name], "status": "pending"}
        report["helpers"].append(item)
        try:
            data = (run / name).read_bytes()
            snapshots[name] = data
            target = results / "sources" / name
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(data)
            item["source_sha256"] = sha256(data)
            item["source_git_blob_sha1"] = hashlib.sha1(
                b"blob " + str(len(data)).encode() + b"\0" + data
            ).hexdigest()
            item["source_bytes"] = len(data)
            item["expected_sha256"] = entry.get("sha256")
            item["source_hash_matches"] = item["source_sha256"] == entry.get("sha256")
            item["declarations_match_manifest"] = entry.get("declarations") == DECLARATIONS[name]
            actual_theorems = re.findall(
                r"(?m)^\s*theorem\s+([A-Za-z_][A-Za-z0-9_']*)", stripped_lean(data.decode("utf-8"))
            )
            item["theorem_inventory_matches"] = sorted(actual_theorems) == sorted(
                declaration.rsplit(".", 1)[1] for declaration in DECLARATIONS[name]
            )
            item["forbidden_source_tokens"] = re.findall(
                r"\b(?:sorry|admit|axiom|native_decide)\b", stripped_lean(data.decode("utf-8"))
            )
            if (not item["source_hash_matches"] or item["forbidden_source_tokens"]
                    or not item["declarations_match_manifest"] or not item["theorem_inventory_matches"]):
                item["status"] = "source_preflight_failed"
        except (OSError, UnicodeError) as error:
            item["status"] = "source_preflight_failed"
            item["error"] = str(error)

    def command(label, argv, cwd=None, timeout=60, stdin=None):
        return recorder.run(label, argv, cwd or evidence, env, timeout, stdin)

    def require_output(label, argv, expected_text, cwd=None):
        result = command(label, argv, cwd)
        actual = recorder.stdout(result).strip()
        if result["exit_code"] != 0 or actual != expected_text:
            problems.append(f"{label}: expected {expected_text!r}, observed {actual!r}")
            return False
        return True

    if env.get("GITHUB_REPOSITORY") != REPOSITORY or env.get("GITHUB_REF") != f"refs/heads/{BRANCH}":
        problems.append("This workflow is restricted to the exact math-work worker branch.")
        can_compile = False
    if not re.fullmatch(r"[0-9a-f]{40}", env.get("GITHUB_SHA", "")):
        problems.append("GITHUB_SHA is missing or malformed.")
        can_compile = False
    else:
        can_compile = require_output("evidence-head", ["git", "rev-parse", "HEAD"], env["GITHUB_SHA"]) and can_compile
    can_compile = require_output("formal-head", ["git", "rev-parse", "HEAD"], FC_COMMIT, formal) and can_compile
    try:
        runtime_manifest_bytes = (formal / "lake-manifest.json").read_bytes()
        runtime_manifest = json.loads(runtime_manifest_bytes)
        (results / "formal-lake-manifest.json").write_bytes(runtime_manifest_bytes)
        toolchain_bytes = (formal / "lean-toolchain").read_bytes()
        (results / "formal-lean-toolchain.txt").write_bytes(toolchain_bytes)
        mathlib_entries = [p for p in runtime_manifest["packages"] if p["name"] == "mathlib"]
        if len(mathlib_entries) != 1 or mathlib_entries[0]["rev"] != MATHLIB_COMMIT:
            raise ValueError("Pinned FC manifest has a different Mathlib revision.")
        if toolchain_bytes.decode().strip() != LEAN_TOOLCHAIN:
            raise ValueError("Pinned FC toolchain file differs from the requested Lean version.")
        installer = run / "ci/runtime/elan-init.sh"
        if sha256(installer.read_bytes()) != INSTALLER_SHA256:
            raise ValueError("Archived installer SHA-256 mismatch.")
        report["installer_sha256"] = INSTALLER_SHA256
        report["formal_manifest_sha256"] = sha256(runtime_manifest_bytes)
    except (OSError, ValueError, TypeError, KeyError) as error:
        problems.append(f"Runtime source preflight: {error}")
        can_compile = False
        runtime_manifest = {"packages": []}

    runtime_root = Path(env.get("RUNNER_TEMP", results / "temporary")) / "w15-erdos104-research"
    runtime_root.mkdir(parents=True, exist_ok=True)
    env["ELAN_HOME"] = str(runtime_root / "elan")
    env["XDG_CACHE_HOME"] = str(runtime_root / "cache")
    env["LEAN_NUM_THREADS"] = "1"
    env["PATH"] = str(Path(env["ELAN_HOME"]) / "bin") + os.pathsep + env.get("PATH", "")
    report["requested_pins"] = {
        "formal_conjectures": FC_COMMIT, "mathlib": MATHLIB_COMMIT,
        "lean_toolchain": LEAN_TOOLCHAIN, "lean_commit": LEAN_COMMIT,
    }

    if can_compile:
        bootstrap = command("elan-bootstrap", [
            "sh", str(installer), "-y", "--no-modify-path", "--default-toolchain", "none"
        ], timeout=300)
        if bootstrap["exit_code"] != 0:
            problems.append("Elan bootstrap failed; see complete command logs.")
            can_compile = False
    if can_compile:
        install = command("lean-install", ["elan", "toolchain", "install", LEAN_TOOLCHAIN], timeout=600)
        if install["exit_code"] != 0:
            problems.append("Pinned Lean installation failed; see complete command logs.")
            can_compile = False
    if can_compile:
        command("elan-version", ["elan", "--version"])
        lean_version = command("lean-version", ["lean", "--version"], formal)
        lean_text = recorder.stdout(lean_version).strip()
        report["lean_version_output"] = lean_text
        if lean_version["exit_code"] != 0 or not (
            f"version {LEAN_VERSION}," in lean_text and f"commit {LEAN_COMMIT}," in lean_text
        ):
            problems.append("Lean version or compiler commit differs from the pin.")
            can_compile = False
        command("lake-version", ["lake", "--version"], formal)
    if can_compile:
        cache = command("mathlib-cache", ["lake", "exe", "cache", "get"], formal, timeout=1200)
        if cache["exit_code"] != 0:
            problems.append("Mathlib cache retrieval failed; helper checks will still be attempted if dependency pins are present.")
        report["dependency_heads"] = {}
        for package in runtime_manifest["packages"]:
            name, expected_sha = package["name"], package["rev"]
            folder = formal / runtime_manifest.get("packagesDir", ".lake/packages") / name
            result = command("dependency-" + name, ["git", "rev-parse", "HEAD"], folder)
            actual = recorder.stdout(result).strip()
            report["dependency_heads"][name] = {"expected": expected_sha, "actual": actual}
            if result["exit_code"] != 0 or actual != expected_sha:
                problems.append(f"Dependency {name} has not been checked out at its pinned revision.")
                can_compile = False

    # This helper uses the original definition, but never imports a solved root proof.
    # Build the pristine pinned statement module; its admitted problem is not an
    # approved axiom in the downstream helper audits.
    statement_ready = False
    if can_compile and "PointDeletionStability.lean" in snapshots:
        build = command("formal-erdos104-statement", ["lake", "build", "FormalConjectures.ErdosProblems.«104»"], formal, timeout=1200)
        statement_ready = build["exit_code"] == 0
        if not statement_ready:
            problems.append("Pinned Erdos104 statement module did not build; see exact build logs.")
    write_json(results / "summary.json", report)
    for index, item in enumerate(report["helpers"], start=1):
        name = item["path"]
        if item["status"] == "source_preflight_failed":
            write_json(results / "helpers" / (Path(name).stem + ".json"), item)
            continue
        if not can_compile or (name == "PointDeletionStability.lean" and not statement_ready):
            item["status"] = "blocked_by_runtime_preflight"
            write_json(results / "helpers" / (Path(name).stem + ".json"), item)
            continue
        try:
            data = snapshots[name]
            payload, nonce, marker_line, report_lines = audit_payload(
                data.decode("utf-8"), DECLARATIONS[name]
            )
            augmented = results / "audited-inputs" / name
            augmented.parent.mkdir(parents=True, exist_ok=True)
            augmented.write_bytes(payload)
            result = command(
                f"helper-{index:02d}-{Path(name).stem}",
                ["lake", "env", "lean", "-j1", "--stdin", "--json", "-DautoImplicit=false", "-DwarningAsError=true"],
                formal, timeout=900, stdin=payload,
            )
            audit = audit_stdout(recorder.stdout(result), nonce, marker_line, report_lines)
            source_unchanged = (run / name).read_bytes() == data
            item.update({
                "status": "passed" if result["exit_code"] == 0 and audit["passed"] and source_unchanged else "failed",
                "exit_code": result["exit_code"],
                "timed_out": result["timed_out"],
                "command": result,
                "audited_input_sha256": sha256(payload),
                "audit_marker": nonce,
                "audit_marker_line": marker_line,
                "audit_report_lines": report_lines,
                "audit": audit,
                "source_unchanged": source_unchanged,
            })
        except Exception as error:
            item["status"] = "verification_exception"
            item["error"] = f"{type(error).__name__}: {error}"
        write_json(results / "helpers" / (Path(name).stem + ".json"), item)
        write_json(results / "summary.json", report)

    for label, folder, expected_sha in [
        ("evidence-final", evidence, env.get("GITHUB_SHA", "")),
        ("formal-final", formal, FC_COMMIT),
        ("mathlib-final", formal / ".lake/packages/mathlib", MATHLIB_COMMIT),
    ]:
        require_output(label + "-head", ["git", "rev-parse", "HEAD"], expected_sha, folder)
        dirty = command(label + "-tracked-diff", ["git", "diff", "--name-only", "HEAD", "--"], folder)
        if dirty["exit_code"] != 0 or recorder.stdout(dirty).strip():
            problems.append(f"{label}: tracked source changed or could not be inspected.")
    report["completed_at"] = utc_now()
    report["passed"] = not problems and all(h["status"] == "passed" for h in report["helpers"])
    write_json(results / "summary.json", report)
    summary_lines = [
        "# W15 Erdős 104 research-helper verification",
        "",
        "This verifies the listed research source files only. It is not the official target checker and does not prove the full Erdős 104 statement.",
        "",
        "| Helper | Result | Source SHA-256 |",
        "| --- | --- | --- |",
    ]
    summary_lines += [f"| {h['path']} | {h['status']} | {h.get('source_sha256', 'unavailable')} |" for h in report["helpers"]]
    if problems:
        summary_lines += ["", "## Runtime and manifest issues", ""] + ["- " + issue for issue in problems]
    summary_lines += ["", "Complete commands, versions, immutable pins, source snapshots, raw stdout/stderr, and axiom reports are in the uploaded artifact.", ""]
    summary = "\n".join(summary_lines)
    (results / "SUMMARY.md").write_text(summary)
    if env.get("GITHUB_STEP_SUMMARY"):
        with open(env["GITHUB_STEP_SUMMARY"], "a") as handle:
            handle.write(summary)
    print(json.dumps({"passed": report["passed"], "helpers": [
        {"path": h["path"], "status": h["status"]} for h in report["helpers"]
    ], "setup_issues": problems}), flush=True)
    return 0 if report["passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())

