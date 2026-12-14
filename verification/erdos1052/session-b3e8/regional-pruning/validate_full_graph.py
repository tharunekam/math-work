#!/usr/bin/env python3
"""Validate an actual full constant graph; never grant a Lean/pruning verdict.

This tool is source-only infrastructure until the prepared Lean collector has
itself run against a freshly verified, hash-bound unpruned leaf and guard.
It intentionally refuses the old relevant-constant projection schema.
"""

import argparse
import hashlib
import json
from pathlib import Path


SCHEMA = "e1052-full-regional-constant-graph-v1"
KERNEL_FIELDS = ("type_dependencies", "value_dependencies", "kernel_structural_dependencies")
SOURCE_FIELD = "source_mutual_group_dependencies"
PUBLICATION_ROOTS = {
    "E1052SessionB3e8.Region10321.registered",
    "E1052SessionB3e8.Region10321Guard.exact_registered_contract",
}
RETAINED_ROOTS = PUBLICATION_ROOTS | {
    "E1052SessionB3e8.RegionBridge.RejectedSearchesIn",
    "E1052SessionB3e8.RegionBridge.rejected_search_at_of_local_rows",
    "E1052SessionB3e8.RegionBridge.rejected_searches_in_of_local_rows",
    "E1052SessionB3e8.RegionBridge.registered_in_of_rejected_searches",
    "E1052SessionB3e8.RegionBridge.registered_in_of_local_rows",
    "WitegRejectedCover.covers", "WitegRejectedCover.ordinaryRows", "WitegRejectedCover.sixHoleRows",
    "WitegNumericInstructions.expand", "WitegNumericInstructions.test", "WitegNumericInstructions.single",
    "WitegDyadicSingle.guarded_sound",
    "E1052H3B3e8.NumericPacking.unpack", "E1052H3B3e8.NumericPacking.d",
    "E1052SessionB3e8.PackedPath.decode",
    "E1052Session9a73.checkCachedFrontierSegment_preserves_residual",
    "E1052SessionB3e8.Row841Compact.complete_frontier",
    "E1052SessionB3e8.Row841Compact.residual_closed",
    "E1052SessionB3e8.Row841Compact.accepted", "E1052SessionB3e8.Row841Compact.closed",
    "E1052SessionB3e8.FilteredRows.AllClosed", "E1052SessionB3e8.FilteredRows.allClosed_each",
    "E1052SessionB3e8.FilteredRows.closed_in_of_filter",
    "E1052SessionB3e8.FilteredRows.ordinary_filter_10321",
    "E1052SessionB3e8.FilteredRows.holes_filter_10321",
    "E1052SessionB3e8.FilteredRows.ordinary_at_10321", "E1052SessionB3e8.FilteredRows.holes_at_10321",
}
FLAGS = {
    "namespace_filter_applied": False,
    "all_source_module_declarations_collected": True,
    "theorem_and_opaque_values_included": True,
    "recursor_rule_rhs_included": True,
    "kernel_and_source_group_edges_separate": True,
    "complete": True,
}


def need(condition, message):
    if not condition:
        raise ValueError(message)


def name_set(value, label):
    need(isinstance(value, list) and all(isinstance(x, str) and x for x in value), label)
    need(len(value) == len(set(value)), label + ": duplicate names")
    return set(value)


def reachable(nodes, roots, with_source_groups=False):
    fields = KERNEL_FIELDS + ((SOURCE_FIELD,) if with_source_groups else ())
    seen, pending = set(), list(roots)
    while pending:
        name = pending.pop()
        if name in seen:
            continue
        need(name in nodes, "missing edge target: " + name)
        seen.add(name)
        for field in fields:
            pending.extend(nodes[name][field])
    return seen


def validate(graph):
    need(isinstance(graph, dict) and graph.get("schema") == SCHEMA,
         "require the full graph schema; relevant/filtered graphs are rejected")
    need(graph.get("collector_status") == "ACTUALLY_READ_CHECKED_ENVIRONMENT",
         "source draft is not an actual collector result")
    need(graph.get("trust_level") == 0 and type(graph.get("trust_level")) is int,
         "recorded trust level must be zero")
    for key, expected in FLAGS.items():
        need(graph.get(key) is expected, "required full-graph flag: " + key)
    need(not any(key.startswith("relevant_") for key in graph),
         "a relevant-only projection cannot serve as the graph")
    need(graph.get("missing_constants") == [], "missing constants invalidate reachability")
    source_modules = name_set(graph.get("source_modules"), "source_modules")
    need(source_modules == {"H3Region10321B3e8", "Region10321ContractB3e8"},
         "exact leaf and independent guard modules required")
    raw_nodes = graph.get("nodes")
    need(isinstance(raw_nodes, list) and raw_nodes, "nonempty complete edge inventory")
    need(type(graph.get("constant_count")) is int and len(raw_nodes) == graph["constant_count"],
         "constant_count must equal every exported node")
    nodes, name_components = {}, set()
    for node in raw_nodes:
        need(isinstance(node, dict), "each node is an object")
        name = node.get("name")
        need(isinstance(name, str) and name and name not in nodes,
             "unique unambiguous declaration display names")
        components = node.get("name_components")
        need(isinstance(components, list) and bool(components), "exact Name components required")
        for component in components:
            need(isinstance(component, dict) and len(component) == 1,
                 "one Name constructor per component")
            if "str" in component:
                need(isinstance(component["str"], str), "string Name component")
            else:
                need("num" in component and type(component["num"]) is int and component["num"] >= 0,
                     "natural Name component")
        key = json.dumps(components, ensure_ascii=False, separators=(",", ":"))
        need(key not in name_components, "duplicate structural Name identity")
        name_components.add(key)
        need(node.get("kind") in {"axiom", "definition", "theorem", "opaque", "quotient",
                                  "inductive", "constructor", "recursor"}, "all ConstantInfo kinds represented")
        need(type(node.get("unsafe")) is bool and type(node.get("has_value")) is bool,
             "constant safety/body metadata")
        for field in KERNEL_FIELDS + (SOURCE_FIELD,):
            name_set(node.get(field), name + ": " + field)
        if node["kind"] in {"definition", "theorem", "opaque"}:
            need(node["has_value"], "definition/theorem/opaque body unavailable: " + name)
        need(node.get("defining_module") is None or isinstance(node["defining_module"], str),
             "module identity")
        need("source_range" in node, "missing explicit source-range status")
        nodes[name] = node
    for name, node in nodes.items():
        for field in KERNEL_FIELDS + (SOURCE_FIELD,):
            for target in node[field]:
                need(target in nodes, "export omitted an edge target: " + name + " -> " + target)
    collected = name_set(graph.get("collected_constants"), "collected_constants")
    need(collected == set(nodes), "every reachable constant must have its full direct edges")
    sources = name_set(graph.get("source_declarations"), "source_declarations")
    need(sources == {name for name, node in nodes.items() if node["defining_module"] in source_modules},
         "all declarations of both bound source modules must be collection seeds")
    for module in source_modules:
        need(any(nodes[name]["defining_module"] == module for name in sources),
             "each bound source module must contribute declarations")
    publication = name_set(graph.get("publication_roots"), "publication_roots")
    retained = name_set(graph.get("retained_roots"), "retained_roots")
    need(publication == PUBLICATION_ROOTS, "exact final theorem and independent type guard are mandatory")
    need(retained == RETAINED_ROOTS, "the complete planned retention root set is mandatory")
    seeds = name_set(graph.get("collection_seeds"), "collection_seeds")
    need(seeds == retained | sources, "collection seeds must include all named and all source roots")
    full = reachable(nodes, seeds, True)
    need(full == collected, "full unfiltered closure and exported inventory disagree")
    pub = reachable(nodes, publication)
    keep = reachable(nodes, retained)
    need(pub == name_set(graph.get("publication_reachable"), "publication_reachable"),
         "independent publication closure mismatch")
    need(keep == name_set(graph.get("retained_reachable"), "retained_reachable"),
         "independent named-root closure mismatch")
    return nodes, sources, publication, retained


def assess_removal(graph, removed_names):
    nodes, sources, publication, retained = validate(graph)
    removed = name_set(removed_names, "removed_names")
    need(removed and removed <= sources, "removal must name actual declarations of the bound sources")
    pub_reachable = reachable(nodes, publication)
    named_reachable = reachable(nodes, retained)
    remaining_source = sources - removed
    source_reachable = reachable(nodes, remaining_source | retained, True)
    pub_conflicts = sorted(removed & pub_reachable)
    named_conflicts = sorted(removed & named_reachable)
    source_conflicts = sorted(removed & source_reachable)
    direct_blockers = []
    for name in sorted(remaining_source):
        for field in KERNEL_FIELDS + (SOURCE_FIELD,):
            for target in nodes[name][field]:
                if target in removed:
                    direct_blockers.append({"retained_declaration": name,
                                            "removed_dependency": target, "edge_kind": field})
    return {
        "schema": "e1052-full-regional-graph-removal-assessment-v1",
        "full_graph_structurally_validated": True,
        "all_graph_nodes": len(nodes), "all_source_declarations": len(sources),
        "proposed_removed_declarations": sorted(removed),
        "publication_root_conflicts": pub_conflicts,
        "named_retention_root_conflicts": named_conflicts,
        "retained_source_conflicts": source_conflicts,
        "direct_retained_source_blockers": direct_blockers,
        "compiled_constant_graph_allows_proposal": not (pub_conflicts or named_conflicts or source_conflicts),
        "actual_graph_receipt_and_source_object_bindings_must_be_authenticated_separately": True,
        "lexical_and_tactic_source_references_checked": False,
        "source_span_ownership_and_credits_checked": False,
        "new_pruned_source_compiled": False,
        "new_pruned_source_kernel_replayed": False,
        "exact_original_regional_type_guard_passed": False,
        "pruning_accepted": False,
        "stock_verdict": None,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("graph", type=Path)
    parser.add_argument("removals", type=Path,
                        help="JSON object containing exact actual removed_names, including generated declarations")
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    raw = args.graph.read_bytes()
    graph = json.loads(raw)
    removals = json.loads(args.removals.read_bytes())
    report = assess_removal(graph, removals["removed_names"])
    report["graph_bytes"] = len(raw)
    report["graph_sha256"] = hashlib.sha256(raw).hexdigest()
    args.output.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(json.dumps({"compiled_constant_graph_allows_proposal": report["compiled_constant_graph_allows_proposal"],
                      "all_graph_nodes": report["all_graph_nodes"], "pruning_accepted": False}))
    if not report["compiled_constant_graph_allows_proposal"]:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
