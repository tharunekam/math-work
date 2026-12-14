#!/usr/bin/env python3
"""Source-bound finite case and byte-budget analysis; no Lean or row execution."""

import hashlib
import json
import math
import os
import re
from pathlib import Path


HERE = Path(__file__).resolve().parent
ROOT = Path(os.environ.get("E1052_ANALYSIS_INPUT_ROOT", Path.cwd())).resolve()
WORK = ROOT / "h3-work"
CAP = 524288
SESSION = "sess-20261214-0606-b3e8"


def need(condition, message):
    if not condition:
        raise RuntimeError(message)


def info(path):
    data = Path(path).read_bytes()
    return {"path": str(Path(path).relative_to(ROOT)), "bytes": len(data),
            "sha256": hashlib.sha256(data).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()}


def byte_count(text):
    return len(text.encode("utf-8"))


def without_imports(text):
    return re.sub(r"(?m)^import [^\n]*\n", "", text)


def actions(cell):
    word = cell >> 7
    count = 0
    while word:
        word >>= 1 if word & 1 else 2
        count += 1
    return count


def main():
    need(__debug__, "optimized Python not permitted")
    source_path = WORK / "integrated-bpe-independent-b3e8/H3PrunedPackingB3e8.lean"
    source = source_path.read_text()
    need(info(source_path)["git_blob"] == "65aad54fb775472b5aa1b0f8918bfb7a9ed43c28" and
         byte_count(source) == 458717, "exact BPE source candidate")
    coverage_path = WORK / "coverage-refresh-b3e8/original922-coverage.json"
    coverage = json.loads(coverage_path.read_text())
    rows = coverage["rows"]
    need(len(rows) == 922 and len({r["base"] for r in rows}) == 922, "all922 distinct original w values")
    failures_path = WORK / "coverage-refresh-b3e8/results/summary.json"
    old_failures = set(json.loads(failures_path.read_text())["remaining_indices"])
    need(len(old_failures) == 175, "exact historical failure set, not a current status claim")
    original_by_mode = {}
    for mode, name in [("ordinary", "ordinaryRows"), ("sixHoles", "sixHoleRows")]:
        match = re.search(r"(?m)^def " + name + r" : List Nat := \[([^\]]*)\]", source)
        need(match is not None, "original cover list")
        original_by_mode[mode] = [int(x.strip()) for x in match[1].split(",") if x.strip()]
        mode_rows = sorted((r for r in rows if r["mode"] == mode), key=lambda r: r["original_index"])
        need([r["base"] for r in mode_rows] == original_by_mode[mode], "exact original list order: " + mode)
    table_matches = list(re.finditer(r"(?m)^def (ordinary\d+|sixHoles\d+) : List Nat := \[([^\]]*)\]", source))
    need(len(table_matches) == 24, "all24 original numeric partitions")
    expressions = {"ordinary": [], "sixHoles": []}
    for match in table_matches:
        mode = "ordinary" if match[1].startswith("ordinary") else "sixHoles"
        values = match[2].split(",")
        need(all(re.fullmatch(r"d 0x[0-9a-f]+", x) for x in values), "exact pure-Nat expression grammar")
        expressions[mode] += values
    need({k: len(v) for k, v in expressions.items()} == {"ordinary": 849, "sixHoles": 73}, "all922 encoded cells")
    dictionaries = re.findall(r"let z := \(0x([0-9a-f]+) >>> \(36 \* \(code % 512\)\)\)", source)
    need(len(dictionaries) == 1, "one pinned pure-Nat dictionary")
    dictionary = int(dictionaries[0], 16)
    owned = {680, 688, 689, 706, 708, 719, 724}
    for row in rows:
        expression = expressions[row["mode"]][row["original_index"]]
        code = int(expression[4:], 16)
        value, offset = 0, 0
        while code > 1:
            token = (dictionary >> (36 * (code % 512))) % (1 << 36)
            width = token % 16
            need(1 <= width <= 8, "bounded original dictionary token")
            value += (token >> 4) << offset
            offset += 4 * width
            code >>= 9
        literal = int(row["certificate"], 16)
        need(value == literal, "exact certificate preserved: " + row["id"])
        row["expression"] = expression
        row["encoded_actions"] = actions(literal)
        row["historic_failed"] = row.get("packet_index") in old_failures
        row["known_root_verified"] = row.get("packet_index") in owned
    rows.sort(key=lambda r: r["base"])
    weight = sum(r["encoded_actions"] for r in rows if r["historic_failed"])
    cuts, accumulated = [], 0
    for row in rows:
        accumulated += row["encoded_actions"] if row["historic_failed"] else 0
        if len(cuts) < 3 and 4 * accumulated >= weight * (len(cuts) + 1):
            cuts.append(row["base"])
    need(cuts == [6997, 11689, 19157], "reproducible first-level boundary proposal")
    start_marker = ("section\nnamespace WitegNumericInstructions\nopen WitegForest WitegRejectedCover\n"
                    "open E1052H3B3e8.NumericPacking\n")
    end_marker = "section\nnamespace WitegRejectedCover\nopen WitegForest\ntheorem registered_premise_of_rows"
    need(source.count(start_marker) == source.count(end_marker) == 1, "complete global certificate block boundaries")
    a, b = source.index(start_marker), source.index(end_marker)
    global_table_block = source[a:b]
    finish_print = "#print axioms WitegNumericInstructions.finish\n"
    need(source.count(finish_print) == 1, "one diagnostic dependent on global table finish")
    rest = (source[:a] + source[b:]).replace(finish_print, "")
    need(not any(name in rest for name in ["ordinaryCells", "sixHolesCells", "WitegNumericInstructions.finish"]),
         "no textual references outside measured table block and named diagnostic")
    # This arithmetic is a plan, not an edited Lean file or a dependency-pruning verdict.
    common_after_table_omission = byte_count(rest)
    bridge_path = WORK / "region-bridge-b3e8/lemmas/E1052SessionB3e8/RegionBridge.lean"
    bridge_flat = byte_count(without_imports(bridge_path.read_text()))
    shared_paths = [WORK / "block-proof-b3e8/project-02/lemmas/H3ResidualF2f3/Composition.lean",
                    WORK / "block-proof-b3e8/project-02/lemmas/H3SegmentedF2f3/Adapter.lean"]
    shared_flat = sum(byte_count(without_imports(p.read_text())) for p in shared_paths)
    benchmark_commands_path = WORK / "block-proof-b3e8/attempt-02/commands.json"
    benchmark_commands = json.loads(benchmark_commands_path.read_text())
    benchmark_compile = next(c for c in benchmark_commands if c["label"] == "compile-BlockChecksB3e8")
    benchmark_kernel = next(c for c in benchmark_commands if c["label"] == "kernel-BlockChecksB3e8")
    benchmark_budget_path = WORK / "block-proof-b3e8/budget.json"
    benchmark_budget = json.loads(benchmark_budget_path.read_text())
    benchmark_row = next(r for r in rows if r.get("packet_index") == 706)
    own_sources = {}
    for packet in sorted(owned):
        directory = ROOT / "math-work/lemmas/E1052SessionB3e8" / ("Row" + str(packet))
        sources = sorted(directory.glob("*.lean"))
        need(len(sources) >= 24, "previously accepted owned row source inventory")
        own_sources[packet] = {"files": [info(p) for p in sources],
                              "bytes": sum(p.stat().st_size for p in sources),
                              "without_imports_bytes": sum(byte_count(without_imports(p.read_text())) for p in sources)}
    regions = []
    for i in range(4):
        lo = None if i == 0 else cuts[i - 1]
        hi = None if i == 3 else cuts[i]
        selected = [r for r in rows if (lo is None or lo < r["base"]) and (hi is None or r["base"] <= hi)]
        predicate = "w ≤ " + str(hi) if lo is None else str(lo) + " < w" if hi is None else str(lo) + " < w ∧ w ≤ " + str(hi)
        data_source = "namespace E1052SessionB3e8.RegionData" + str(i + 1) + "\nopen E1052H3B3e8.NumericPacking\n"
        for mode in ["ordinary", "sixHoles"]:
            members = [r for r in selected if r["mode"] == mode]
            data_source += "def " + mode + "Bases : List Nat := [" + ",".join(str(r["base"]) for r in members) + "]\n"
            data_source += "def " + mode + "Certs : List Nat := [" + ",".join(r["expression"] for r in members) + "]\n"
        data_source += "end E1052SessionB3e8.RegionData" + str(i + 1) + "\n"
        inherited = sum(r["accepted"] for r in selected)
        ours = [r["packet_index"] for r in selected if r["known_root_verified"]]
        common_and_data = common_after_table_omission + bridge_flat + shared_flat + byte_count(data_source)
        hard = [r for r in selected if r["historic_failed"]]
        model_seconds = sum(r["encoded_actions"] for r in hard) / benchmark_row["encoded_actions"] * benchmark_compile["elapsed_seconds"]
        regions.append({
            "region": i + 1, "predicate": predicate, "lower_exclusive": lo, "upper_inclusive": hi,
            "ordinary_obligations": sum(r["mode"] == "ordinary" for r in selected),
            "six_hole_obligations": sum(r["mode"] == "sixHoles" for r in selected),
            "total_original_obligations": len(selected), "original_bases": [r["base"] for r in selected],
            "historical175_failure_members": len(hard),
            "all_encoded_actions": sum(r["encoded_actions"] for r in selected),
            "historically_failed_encoded_actions": sum(r["encoded_actions"] for r in hard),
            "inherited_authenticated_at_0637_utc": inherited,
            "additionally_authenticated_owned_packets": ours,
            "completion_not_reaudited_here": len(selected) - inherited - len(ours),
            "certificate_expression_bytes": sum(byte_count(r["expression"]) for r in selected),
            "regional_data_definition_bytes": byte_count(data_source),
            "provisional_common_bridge_data_and_shared_helpers_bytes": common_and_data,
            "provisional_remaining_512KiB_bytes": CAP - common_and_data,
            "known_owned_unchanged_flat_row_bytes": sum(own_sources[p]["without_imports_bytes"] for p in ours),
            "known_owned_unchanged_flat_total_alone_bytes": common_and_data + sum(own_sources[p]["without_imports_bytes"] for p in ours),
            "hypothetical_all_hard_rows_at_row706_compact_proof_bytes": len(hard) * benchmark_budget["compact_without_imports_bytes"],
            "that_analogy_excludes_all_cursor_data_and_other_rows": True,
            "one_point_action_scaled_hard_compile_seconds": round(model_seconds, 3),
            "runtime_model_is_not_a_bound_or_a_gate_prediction": True,
        })
    need(sum(r["total_original_obligations"] for r in regions) == 922 and
         sum(r["ordinary_obligations"] for r in regions) == 849 and
         sum(r["six_hole_obligations"] for r in regions) == 73 and
         sum(r["historical175_failure_members"] for r in regions) == 175,
         "complete disjoint original obligation accounting")
    parent_path = WORK / "region-bridge-b3e8/canonical-parent.lean"
    parent = parent_path.read_text()
    canonical_body = parent.split("def H3 : Prop := ", 1)[1].split(
        "\n\n/-- Bound the binary exponent for the surviving even exponents and large Fermat primes. -/", 1)[0]
    head = "∀ n w z s : ℕ, "
    need(canonical_body.startswith(head), "original H3 binder")
    target = "OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R2_H1_R1_H1_R1.H3"
    imported = target.removesuffix(".H3").replace("OMA.", "OMAReductions.", 1)
    proposed_namespace = target.replace(".H3", "_H3_R1")
    draft = "import " + imported + "\n\n/-!\n# Draft exhaustive mathematical regions for the registered H3 assertion\n\n"
    draft += "Source-only architecture proposal by " + SESSION + ".\n"
    draft += "R1 is an unreserved illustrative slot. No canonical reduction or PR is created.\n"
    draft += "Every child retains the complete original arithmetic hypotheses and conclusion.\n-/\n\n"
    draft += "namespace " + proposed_namespace + "\n\n"
    for region in regions:
        body = head + "(" + region["predicate"] + ") → " + canonical_body[len(head):]
        need(len(body) <= 2000, "individual inline H body size")
        region["inline_H_body_characters"] = len(body)
        region["inline_H_body_bytes"] = byte_count(body)
        draft += "def H" + str(region["region"]) + " : Prop := " + body + "\n\n"
    draft += "theorem main : H1 → H2 → H3 → H4 → " + target + " := by\n"
    draft += "  intro h1 h2 h3 h4 n w z s inputs lo large residue binary multiple height divisor\n"
    draft += "  by_cases a : w ≤ 6997\n"
    draft += "  · exact h1 n w z s a inputs lo large residue binary multiple height divisor\n"
    draft += "  · by_cases b : w ≤ 11689\n"
    draft += "    · exact h2 n w z s ⟨by omega, b⟩ inputs lo large residue binary multiple height divisor\n"
    draft += "    · by_cases c : w ≤ 19157\n"
    draft += "      · exact h3 n w z s ⟨by omega, c⟩ inputs lo large residue binary multiple height divisor\n"
    draft += "      · exact h4 n w z s (by omega) inputs lo large residue binary multiple height divisor\n\n"
    draft += "end " + proposed_namespace + "\n"
    (HERE / "FourRegionProposal.lean").write_text(draft)
    inventory = [{"mode": r["mode"], "base": r["base"], "original_index": r["original_index"],
                  "packet_index": r.get("packet_index"), "certificate_sha256": hashlib.sha256(r["certificate"].encode()).hexdigest(),
                  "expression_sha256": hashlib.sha256(r["expression"].encode()).hexdigest(),
                  "encoded_actions": r["encoded_actions"], "historically_failed": r["historic_failed"],
                  "region": next(p["region"] for p in regions if r["base"] in p["original_bases"])} for r in rows]
    (HERE / "all922-obligations.json").write_text(json.dumps(inventory, indent=2, sort_keys=True) + "\n")
    # Further divisions are mathematical interval partitions, not a claim that a
    # particular number of terminal files will fit or meet the stock checker.
    nested_models = []
    groups = [rows]
    for depth in range(1, 4):
        children = []
        for group in groups:
            group_weight = sum(r["encoded_actions"] for r in group if r["historic_failed"])
            subtotal, boundaries = 0, []
            for row in group:
                subtotal += row["encoded_actions"] if row["historic_failed"] else 0
                if len(boundaries) < 3 and 4 * subtotal >= group_weight * (len(boundaries) + 1):
                    boundaries.append(row["base"])
            need(len(boundaries) == 3 and len(set(boundaries)) == 3,
                 "nonempty distinct nested illustrative intervals")
            previous = None
            for upper in boundaries + [None]:
                child = [r for r in group if (previous is None or previous < r["base"])
                         and (upper is None or r["base"] <= upper)]
                need(bool(child), "every nested illustrative interval has original obligations")
                children.append(child)
                previous = upper
        groups = children
        need(len(groups) == 4 ** depth and sum(map(len, groups)) == 922 and
             len({r["base"] for group in groups for r in group}) == 922,
             "nested partitions retain all922 disjoint obligations")
        hard_counts = [sum(r["historic_failed"] for r in group) for group in groups]
        hard_actions = [sum(r["encoded_actions"] for r in group if r["historic_failed"])
                        for group in groups]
        times = [n / benchmark_row["encoded_actions"] * benchmark_compile["elapsed_seconds"]
                 for n in hard_actions]
        nested_models.append({
            "depth": depth, "terminal_intervals": len(groups),
            "original_obligations_min": min(map(len, groups)),
            "original_obligations_max": max(map(len, groups)),
            "historical175_failure_members_min": min(hard_counts),
            "historical175_failure_members_max": max(hard_counts),
            "historical_failed_encoded_actions_min": min(hard_actions),
            "historical_failed_encoded_actions_max": max(hard_actions),
            "one_point_action_scaled_seconds_min": round(min(times), 3),
            "one_point_action_scaled_seconds_max": round(max(times), 3),
            "runtime_is_not_a_bound_or_gate_prediction": True,
            "each_child_inline_original_H3_under_its_interval": True,
            "reduction_files_created_or_published": 0,
            "interval_original_obligation_spans": [[g[0]["base"], g[-1]["base"], len(g)] for g in groups],
        })
    singleton = next(r for r in rows if r["base"] == 10321)
    need(singleton["mode"] == "sixHoles" and singleton["original_index"] == 32 and
         singleton["packet_index"] == 841 and
         [x for x in original_by_mode["ordinary"] if x == 10321] == [] and
         [x for x in original_by_mode["sixHoles"] if x == 10321] == [10321],
         "source-level exact singleton cover; not a Lean closure proof")
    frontier_manifest_path = WORK / "frontier-block-b3e8/source-manifest.json"
    frontier_manifest = json.loads(frontier_manifest_path.read_text())
    need(frontier_manifest["candidate_flattened_bytes_including_unchanged_shared_helpers"] == 46077,
         "frozen compact frontier source measurement")
    accepted_prefix_index_path = HERE / "inputs/integrated-prefix-actual-index.json"
    accepted_prefix_review_path = HERE / "inputs/integrated-prefix-independent-actual-review.json"
    accepted_prefix_index = json.loads(accepted_prefix_index_path.read_text())
    accepted_prefix_review = json.loads(accepted_prefix_review_path.read_text())
    need(accepted_prefix_index["run_id"] == accepted_prefix_review["run_id"] == 49254246286 and
         accepted_prefix_index["strict_compiles"] == accepted_prefix_review["strict_compiles"] == 2 and
         accepted_prefix_index["independent_kernel_replays"] == accepted_prefix_review["independent_kernel_replays"] == 2 and
         accepted_prefix_index["full_H3_proof"] is False and
         accepted_prefix_review["proof_commands"][0]["source"]["git_blob"] == info(source_path)["git_blob"],
         "the budgeted integrated prefix is now actually accepted conditionally")
    report = {
        "schema": "e1052-four-region-canonical-architecture-analysis-v1", "session_id": SESSION,
        "status": "SOURCE_BOUND_MATHEMATICAL_PARTITION_AND_PROVISIONAL_BUDGETS_ONLY",
        "canonical_parent": info(parent_path), "candidate_prefix": info(source_path),
        "integrated_prefix_actual_acceptance": {
            "run_id": 49254246286, "job_id": 151531751150,
            "source_commit": accepted_prefix_index["source_commit"],
            "receipt_index": info(accepted_prefix_index_path),
            "independent_actual_review": info(accepted_prefix_review_path),
            "exact_source_matches_accepted_object": True,
            "strict_compiles": 2, "separate_kernel_replays": 2,
            "named_allowed_axiom_reports": 32, "literal_values": 922, "literal_tables": 24,
            "proof_commands": accepted_prefix_review["proof_commands"],
            "full_H3_proof": False, "concrete_row_closures_supplied": 0,
        },
        "region_bridge_actual_run": 49252946790,
        "region_bridge_actual_completion_index": "a6684f1815439fd187908a03b01509f1f6da1e20",
        "canonical_import_and_target": {"import": imported, "target": target},
        "primary_checker_sources": json.loads((HERE / "inputs/source-bindings.json").read_text()),
        "stock_limits": {
            "submission_source_bytes": 524288, "reduction_H_count_min": 2, "reduction_H_count_max": 4,
            "each_H_body_character_limit": 2000, "reduction_auxiliary_defining_declarations_allowed": False,
            "check_sh_canonical_build_timeout_seconds": 1200,
            "check_sh_submission_compile_guard_axiom_timeout_seconds": 1800,
            "separate_leanchecker_invocation_in_stock_check_sh": False,
            "trusted_statement_kernel_guard_maxHeartbeats": 200000,
            "trusted_statement_kernel_guard_maxRecDepth": 512,
            "explicit_Lean_M_flag_in_stock_check_sh": None,
            "batch_outer_timeout_seconds": 3400, "batch_outer_kill_after_seconds": 30,
            "batch_standard_per_check_MemoryMax": "6G", "batch_standard_solo_retry_MemoryMax": "13G",
            "batch_scope_MemorySwapMax": 0,
            "batch_cap_requires_available_systemd_scope": True,
            "direct_check_proof_workflow_timeout_minutes": 60,
            "direct_check_proof_explicit_memory_cap": None,
            "research_region_gate_compile_replay_timeout_seconds_each": 1200,
            "research_region_gate_canonical_build_timeout_seconds": 2400,
            "research_gate_is_not_the_stock_verdict": True,
        },
        "original_obligations": {"ordinary": 849, "sixHoles": 73, "total": 922,
                                 "distinct_bases": 922, "omitted": 0, "duplicated": 0},
        "boundary_selection": "Balance encoded instruction counts of the fixed historical175 failed-row set; this is not a current unproved-row count or a runtime proof.",
        "cuts": cuts, "regions": regions,
        "further_exhaustive_interval_models": nested_models,
        "singleton_feasibility_experiment": {
            "region": "w = 10321", "original_mode": singleton["mode"],
            "original_index": singleton["original_index"], "packet_index": singleton["packet_index"],
            "ordinary_filter_python_result": [], "six_holes_filter_python_result": [10321],
            "these_filter_equalities_still_require_Lean_in_the_leaf_gate": True,
            "original_encoded_instruction_count": singleton["encoded_actions"],
            "original_execution_action_count_from_frontier_manifest": frontier_manifest["original_action_count"],
            "required_trailing_zero_opcodes_preserved": frontier_manifest["trailing_zero_opcodes_retained"],
            "compact_frontier_source_manifest": info(frontier_manifest_path),
            "compact_frontier_with_shared_helpers_bytes": 46077,
            "hypothetical_common_plus_bridge_plus_frontier_bytes": common_after_table_omission + bridge_flat + 46077,
            "this_excludes_filtered_list_helper_and_final_exact_inline_main_bytes": True,
            "original_frontier_certificate_is_already_in_that_row_fragment": True,
            "actual_end_to_end_single_file_gate_pass_not_claimed": True,
            "row_closure_premises_must_all_be_discharged": True,
            "full_original_arithmetic_inputs_and_conclusion_required": True,
            "new_upstream_reduction_or_submission": False,
        },
        "size_components": {"original_BPE_candidate_bytes": byte_count(source),
                            "measured_global_certificate_namespace_block_bytes": byte_count(global_table_block),
                            "its_finish_diagnostic_bytes": byte_count(finish_print),
                            "hypothetical_prefix_without_that_block_bytes": common_after_table_omission,
                            "full_original_cover_lists_and_masks_retained": True,
                            "pure_Nat_dictionary_retained": True,
                            "flattened_verified_region_bridge_bytes": bridge_flat,
                            "flattened_common_segment_helpers_bytes": shared_flat,
                            "table_omission_not_yet_dependency_or_Lean_verified": True,
                            "no_edited_pruned_Lean_leaf_was_written": True},
        "known_owned_raw_source_components": own_sources,
        "runtime_and_compact_source_calibration": {
            "source_budget": info(benchmark_budget_path), "command_receipts": info(benchmark_commands_path),
            "row706_encoded_actions": benchmark_row["encoded_actions"], "original_segments": 27,
            "compact_proof_without_imports_bytes": benchmark_budget["compact_without_imports_bytes"],
            "unchanged_cursors_bytes": benchmark_budget["unchanged_cursors_bytes"],
            "strict_compile_seconds": benchmark_compile["elapsed_seconds"],
            "separate_kernel_seconds": benchmark_kernel["elapsed_seconds"],
            "compile_sampled_peak_rss_bytes": benchmark_compile["peak_sampled_group_rss_bytes"],
            "kernel_sampled_peak_rss_bytes": benchmark_kernel["peak_sampled_group_rss_bytes"],
            "cross_machine_load_and_row_costs_make_linear_extrapolation_nonbinding": True},
        "completion_inventory_scope": {
            "historical_source_bound_accepted": 748, "historical_snapshot": coverage["observed_head"],
            "additional_owned_exact_rows_authenticated": sorted(owned),
            "known_authenticated_lower_bound": 755,
            "other_peer_completions_not_reaudited_here": 167,
            "this_is_not_current_global_coverage_or_an_unproved_count": True,
        },
        "required_before_pruning_or_publication": [
            "Obtain a full unfiltered constant dependency graph rooted in the actually compiled regional theorem and required single/test/decoder plus all selected closure proofs.",
            "Prune only genuinely unused certificate data and declarations; retain original global cover lists, masks, complete original row parameters and the exact inline H3 bodies.",
            "For each region prove membership in the filtered ordinary and six-hole lists, then every selected original closure; apply the actually verified regional bridge.",
            "Recompile and separately replay each flattened regional candidate; exact size arithmetic is not an accepted proof.",
            "Measure complete per-file runtime and resident memory against the unchanged stock gate; four top-level regions need not be four terminal proof files.",
            "Use further genuine exhaustive interval subdivisions with2–4 inline mathematical H propositions when actual leaf bytes or time require them.",
            "Prepare all terminal proofs concretely and re-audit all922 obligations before publishing any decomposition; thereafter submit one canonical reduction per PR and wait for its merge before filing children.",
            "Refresh upstream main, duplicate/priority status and available reduction suffix immediately before any submission.",
        ],
        "new_Lean_execution": False, "row_computations": 0, "new_row_claims": 0,
        "upstream_mutations": False, "Git_refs_changed": False,
        "concrete_row_closures_supplied": 0, "full_H3_proof": False, "stock_verdict": None,
    }
    report["proposal_source"] = info(HERE / "FourRegionProposal.lean")
    report["all922_inventory"] = info(HERE / "all922-obligations.json")
    report["input_coverage"] = info(coverage_path)
    report["input_historical_failures"] = info(failures_path)
    reproduction_inputs = [source_path, coverage_path, failures_path, bridge_path, parent_path,
                           benchmark_budget_path, benchmark_commands_path, frontier_manifest_path] + shared_paths
    reproduction_inputs += [ROOT / item["path"] for row in own_sources.values() for item in row["files"]]
    # Existing immutable blobs may be materialized at these exact relative paths;
    # no authenticated ZIP or native object is needed for this static analyzer.
    (HERE / "reproduction-bindings.json").write_text(json.dumps({
        "schema": "e1052-static-architecture-input-bindings-v1",
        "root_environment_variable": "E1052_ANALYSIS_INPUT_ROOT",
        "command": "python3 -I -B analyze.py",
        "all_inputs_must_match_bytes_sha256_and_Git_blob": True,
        "inputs": [info(p) for p in reproduction_inputs],
        "same_directory_inputs": ["inputs/source-bindings.json",
                                  "inputs/integrated-prefix-actual-index.json",
                                  "inputs/integrated-prefix-independent-actual-review.json"],
        "source_input_only_no_Lean_native_objects_required": True,
    }, indent=2, sort_keys=True) + "\n")
    report["reproduction_bindings"] = info(HERE / "reproduction-bindings.json")
    (HERE / "report.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(json.dumps({"cuts": cuts, "common_bytes": common_after_table_omission,
                      "bridge_flat_bytes": bridge_flat, "shared_helpers_flat_bytes": shared_flat,
                      "regions": [{k: p[k] for k in ["region", "predicate", "ordinary_obligations", "six_hole_obligations",
                          "historical175_failure_members", "provisional_common_bridge_data_and_shared_helpers_bytes",
                          "provisional_remaining_512KiB_bytes", "known_owned_unchanged_flat_row_bytes",
                          "one_point_action_scaled_hard_compile_seconds", "inline_H_body_characters"]} for p in regions]}, indent=2))


if __name__ == "__main__":
    main()
