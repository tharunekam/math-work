#!/usr/bin/env python3
"""Read immutable Git blobs and inspect Python ASTs; execute no reviewed program."""
import argparse
import ast
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

SESSION = "sess-20261214-0607-026b"
CLAIM = "12e5ca0719dfd0591a065514600ff1fb68e837b0"
Q1_COMMIT = "401a02b72a3bca705e6ed83b9c1173f990a87fbd"
ROOT_COMMIT = "01717ce337f7e9ac5db11173fc95dcec533c7d10"
SOURCES = {
    "q1_driver": (Q1_COMMIT, "verification/e107-reduced-9538/session-8f15/quadrant1/check.py", "87539ab61a005b6ab78132b161cce976386d2c8a"),
    "q1_request": (Q1_COMMIT, "verification/e107-reduced-9538/session-8f15/quadrant1/request.json", "b17b38cd54980108f1b4aed54881add5e4d4feda"),
    "q1_workflow": (Q1_COMMIT, ".github/workflows/e107-quadrant1-8f15.yml", "15a634e4e0929e91483faa6029172de9125428ee"),
    "q1_closure": (Q1_COMMIT, "lemmas/E107Session8f15/Assemblies/Quadrant1/CloseQuadrant.lean", "53014a7947c3da0642981403afdd7ff2a946f236"),
    "root_driver": (ROOT_COMMIT, "verification/e107-reduced-9538/session-1754/root-group-gate/root-group-check.py", "5c6e36a8efd0da1c5f8b1364dc161d1fb1bb83ad"),
    "root_bootstrap": (ROOT_COMMIT, "verification/e107-reduced-9538/session-1754/root-group-gate/bootstrap-runtime.py", "b23ca318f51553fd77c3c32663522a53b21b853c"),
    "root_workflow": (ROOT_COMMIT, "verification/e107-reduced-9538/session-1754/root-group-gate/workflow.yml", "be0c832b5b2bbc4600a9e36513126d3577247d52"),
    "root_request": (ROOT_COMMIT, "verification/e107-reduced-9538/session-1754/root-group-gate/request.json", "7be4e074634e43ccd0fa0238e967ccd773887788"),
}


def binding(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}


def assignment(tree, name):
    nodes = [node for node in tree.body if isinstance(node, ast.Assign)
             and any(isinstance(target, ast.Name) and target.id == name for target in node.targets)]
    assert len(nodes) == 1, name
    return ast.literal_eval(nodes[0].value)


def calls(tree, method):
    return [node for node in ast.walk(tree) if isinstance(node, ast.Call)
            and isinstance(node.func, ast.Attribute) and node.func.attr == method]


def one_line(source, text):
    lines = [i for i, line in enumerate(source.splitlines(), 1) if text in line]
    assert len(lines) == 1, (text, lines)
    return lines[0]


def excerpt(source, low, high):
    return [{"line": i, "text": line} for i, line in enumerate(source.splitlines(), 1)
            if low <= i <= high]


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--repository", type=Path, required=True)
    cli.add_argument("--observation", type=Path, required=True)
    cli.add_argument("--output", type=Path, required=True)
    args = cli.parse_args()
    assert not args.output.exists(), "Do not replace an existing review"
    env = dict(os.environ, GIT_NO_LAZY_FETCH="1")
    content, pins = {}, {}
    for key, (commit, path, expected) in SOURCES.items():
        raw = subprocess.check_output(["git", "show", commit + ":" + path],
                                      cwd=args.repository, env=env)
        actual = binding(raw)
        assert actual["git_blob"] == expected, key
        content[key] = raw.decode("utf-8")
        pins[key] = {"commit": commit, "path": path, **actual}
    q1, root, bootstrap = [ast.parse(content[key]) for key in
                           ("q1_driver", "root_driver", "root_bootstrap")]
    q1_query = [node for node in calls(q1, "check_output")
                if any(isinstance(v, ast.Constant) and v.value == "LEAN_PATH" for v in ast.walk(node))]
    root_query = [node for node in calls(root, "check_output")
                  if any(isinstance(v, ast.Constant) and v.value == "LEAN_PATH" for v in ast.walk(node))]
    assert len(q1_query) == len(root_query) == 1
    q1_directory_calls = sorted(node.lineno for node in calls(q1, "is_dir"))
    root_directory_calls = sorted(node.lineno for node in calls(root, "is_dir"))
    bootstrap_directory_calls = sorted(node.lineno for node in calls(bootstrap, "is_dir"))
    q1_guard = one_line(content["q1_driver"], 'need(all(p.is_dir() for p in paths), "Missing genuine Lean search root")')
    q1_saved = one_line(content["q1_driver"], 'result["native_search_roots"]')
    root_saved = one_line(content["root_driver"], 'result["native_search_roots"]')
    assert q1_query[0].lineno < q1_guard < q1_saved
    # ZipInfo.is_dir classifies ZIP members; it does not query Lean search paths.
    assert q1_directory_calls == [146, q1_guard]
    assert root_directory_calls == [341] and bootstrap_directory_calls == []
    assert ast.get_source_segment(content["q1_driver"], calls(q1, "is_dir")[0]) == "i.is_dir()"
    assert ast.get_source_segment(content["root_driver"], calls(root, "is_dir")[0]) == "info.is_dir()"
    root_uses = sorted({node.lineno for node in ast.walk(root)
                        if isinstance(node, ast.Name) and node.id == "roots"})
    assert root_uses == [529, 530, 531, 533]
    assert not any(isinstance(node, ast.Constant) and node.value == "printenv"
                   for node in ast.walk(bootstrap))
    flags = assignment(q1, "STRICT")
    assert flags == assignment(root, "FLAGS")
    q1_request, root_request = [json.loads(content[key]) for key in ("q1_request", "root_request")]
    assert flags == q1_request["execution"]["strict_compiler_flags"]
    assert flags == root_request["execution"]["strict_compiler_flags"]
    assert q1_request["runtime"] == root_request["runtime"]
    assert root_request["runtime_setup"]["recipe"]["git_blob"] == pins["root_bootstrap"]["git_blob"]
    assert root_request["runtime_setup"]["recipe"]["sha256"] == pins["root_bootstrap"]["sha256"]
    assert root_request["quadrants"][0]["source"]["git_blob"] == pins["q1_closure"]["git_blob"]
    assert root_request["quadrants"][0]["source"]["sha256"] == pins["q1_closure"]["sha256"]
    assert root_request["execution"]["new_module_order"][:2] == [
        "E107Quadrant1Close8f15", "E107Quadrant2Assembly8f15"]
    assert root_request["execution"]["new_modules"] == 6
    assert root_request["execution"]["strict_compile_kernel_commands"] == 12
    assert root_request["execution"]["literal_examples"] == 6
    assert root_request["execution"]["named_axiom_reports"] == 6
    assert q1_request["execution"]["native_timeout_seconds"] == root_request["execution"]["per_command_timeout_seconds"] == 1800
    assert q1_request["execution"]["outer_kill_grace_seconds"] == root_request["execution"]["kill_grace_seconds"] == 30
    assert '["timeout", "--kill-after=30s", "1800s"] + argv' in content["root_driver"]
    assert '"timeout", "--kill-after=30s", "1800s", *argv' in content["q1_driver"]
    workflow_minutes = {name: [int(value) for value in re.findall(r"^\s*timeout-minutes:\s*(\d+)\s*$", content[name], re.M)]
                        for name in ("q1_workflow", "root_workflow")}
    assert workflow_minutes == {"q1_workflow": [335], "root_workflow": [300]}
    observation_raw = args.observation.read_bytes()
    observation = json.loads(observation_raw)
    assert observation["diagnostic_run_id"] == 49234384188
    assert observation["original_run_id"] == 49231653350
    observed = observation["summary"]
    assert observed["failure"] == "Missing genuine Lean search root"
    assert observed["commands"] == [] and observed["native"] == {}
    assert len(observed["shared_family_equal"]) == 8 and all(observed["shared_family_equal"].values())
    report = {
        "schema": "e107-q1-root-environment-comparison-v1", "session_id": SESSION,
        "claim_commit": CLAIM, "status": "STATIC_REVIEW_ONLY_NO_NATIVE_EXECUTION",
        "review_program": binding(Path(__file__).read_bytes()), "sources": pins,
        "observation": binding(observation_raw),
        "q1_search_handling": {"query_line": q1_query[0].lineno, "guard_line": q1_guard,
            "roots_recorded_line": q1_saved, "is_dir_calls": q1_directory_calls,
            "failure_precedes_path_recording": True, "excerpt": excerpt(content["q1_driver"], 426, 442)},
        "direct_root_search_handling": {"query_line": root_query[0].lineno,
            "roots_recorded_line": root_saved, "roots_variable_use_lines": root_uses,
            "is_dir_calls": root_directory_calls, "zip_member_classification_lines": [341],
            "equivalent_missing_directory_assertion": False,
            "query_has_explicit_timeout": any(k.arg == "timeout" for k in root_query[0].keywords),
            "ordered_lake_search_roots_preserved": True,
            "excerpt": excerpt(content["root_driver"], 527, 535)},
        "bootstrap_search_handling": {"is_dir_calls": bootstrap_directory_calls,
            "queries_lean_path": False, "provisions_missing_search_roots": False,
            "inherited_setting_guard": excerpt(content["root_bootstrap"], 62, 65),
            "pinned_package_and_genuine_base_build_checks": excerpt(content["root_bootstrap"], 104, 129)},
        "resource_and_source_boundary": {"identical_strict_compiler_flags": flags,
            "per_native_command_timeout_seconds": 1800, "kill_grace_seconds": 30,
            "workflow_timeout_minutes": workflow_minutes,
            "runtime_pins_identical": True, "q1_closure_bytes_preserved": True,
            "root_request_enabled_at_review_commit": root_request["enabled"],
            "direct_gate_execution_contract": root_request["execution"],
            "environment_code_modified": False, "proof_bytes_modified": False,
            "reviewed_drivers_or_runtime_executed": False, "workflow_started": False},
        "findings": [
            "Observed original Q1 failure occurred with zero native commands after all eight shared object families matched.",
            "The exact missing original path and raw Lake output were not recorded; no package name is established.",
            "Neither the independently designed direct-root driver nor its bootstrap contains the failing directory-existence assertion.",
            "Direct-root handling preserves Lake path order and records resolved roots before fresh compilation; actual root existence has not been observed by this static review.",
            "Missing required module objects still cause the existing compiler/kernel gate to fail; absence of an all-directory assertion is not evidence of module availability.",
            "The Lake path metadata query has no explicit per-query timeout; the workflow's 300-minute outer deadline still applies. No change is proposed for this preexisting operational limit.",
            "This review does not authenticate a future hosted result or independently replay the trusted runtime forest or 69 reused modules."
        ],
        "recommendation": {
            "environment_patch_required_for_observed_old_failure": False,
            "provision_directories": False, "launch_duplicate_q1_or_q2_gate": False,
            "consume_direct_gate_only_after": "Actual source-bound strict success, all six fresh compiler/kernel pairs, exact literal/axiom checks, original-artifact coherence and independent result authentication.",
            "retain_original_failure_uncertainty": True,
            "stock_checker_or_upstream_acceptance_asserted": False,
        },
    }
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(json.dumps({"status": report["status"], "report": binding(args.output.read_bytes()),
                      "sources_checked": len(pins), "drivers_executed": False}))


if __name__ == "__main__":
    main()
