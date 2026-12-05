"""Measure readable source and a lower bound for pure declaration deletion on an exact kernel proof."""
from pathlib import Path
from hashlib import sha256
from collections import Counter
import json
import re
import runpy
import sys

class ResultDirectory:
    def __init__(self, directory):
        self.directory = directory

    def read(self, name):
        return (self.directory / name).read_bytes()

results, library = map(Path, sys.argv[1:3])
receipt = ResultDirectory(results)
prune = runpy.run_path(str(library))
graph, sources = prune["extract"](receipt)
root = "ProfiniteDomain.profinite_completion_domain_transfer"
used, external = prune["reachable"](graph, [root])
intervals, unresolved = prune["group_ranges"](graph, used)
output = {}
pieces = ["import OMAStatements.S_mo_361229\n",
          "-- Portions adapted from AxiomMath/Stacks at 012108f61d7f92a6ffc35ec3f263b6da5d438125 (Apache-2.0).\n"]
for mod, source in sources.items():
    line_start = [0]
    for line in source.splitlines(keepends=True):
        line_start.append(line_start[-1] + len(line))
    def position(line, col):
        return line_start[line - 1] + col
    keep = sorted((position(a,b),position(c,d)) for (a,b,c,d),names in intervals[mod].items() if names & used)
    union = []
    for a,b in keep:
        assert 0 <= a <= b <= len(source)
        if union and a <= union[-1][1]:
            union[-1][1] = max(b,union[-1][1])
        else:
            union.append([a,b])
    # Give a source-deletion strategy every possible benefit: discard all section
    # wrappers, options, imports, comments, whitespace and unlocated declarations.
    # The resulting count is a lower bound, not a proposed Lean source format.
    selected = [prune["without_comments"](source[a:b]) for a,b in union]
    floor = sum(len("".join(s.split()).encode()) for s in selected)
    missing = sorted(n for n in unresolved if graph[n]["module"] == mod)
    body,groups,dropped = prune["prune_module"](source, intervals[mod], used, bool(missing))
    pieces.extend(["section\n",body,"end\n"])
    output[mod] = {"original_bytes":len(source.encode()), "graph_constants":sum(r["module"]==mod for r in graph.values()),
                   "reachable_constants":sum(graph[n]["module"]==mod for n in used),
                   "disjoint_reachable_source_ranges":union, "reachable_source_range_count":len(union),
                   "reachable_noncomment_nonwhitespace_bytes":floor, "ordinary_pruned_body_bytes":len(body.encode()),
                   "whole_module_retained_due_to_missing_locations":missing,
                   "merged_range_groups":groups,"discarded_range_groups":dropped}
pieces.append("theorem OMA.solution : type_of% @_root_.OMA.S_mo_361229.main :=\n  ProfiniteDomain.profinite_completion_domain_transfer\n")
candidate = "\n".join(pieces).encode()
(results/"direct-sliced-candidate.lean").write_bytes(candidate)
floor = sum(v["reachable_noncomment_nonwhitespace_bytes"] for v in output.values())
report={"schema_version":1, "root":root, "measure":"Complete checked proof-term dependencies including types and values within the nine original source modules, grouped by native declaration ranges.",
    "source_reconstruction":"Each original file is the exact byte prefix before the separately verified, read-only dependency reporter.",
    "scope_of_lower_bound":"Pure source-level declaration deletion, with proof and declaration tokens held fixed. New mathematical proofs or substitutions are outside this lower bound.",
    "canonical_cap_bytes":524288, "original_bytes":sum(r["original_bytes"] for r in output.values()),
    "graph_constants":len(graph),"reachable_constants":len(used),"unlocated_reachable_constants":unresolved,
    "unmapped_dependency_names":sorted(external), "reachable_noncomment_nonwhitespace_bytes":floor,
    "lower_bound_excess_bytes":floor-524288,"ordinary_pruned_candidate_bytes":len(candidate),
    "ordinary_pruned_candidate_sha256":sha256(candidate).hexdigest(),"ordinary_pruned_candidate_compiled":False,
    "module_breakdown":output}
(results/"direct-domain-source-feasibility.json").write_text(json.dumps(report,indent=2,sort_keys=True)+"\n")
print(json.dumps({k:v for k,v in report.items() if k not in {"module_breakdown","unmapped_dependency_names","unlocated_reachable_constants"}},sort_keys=True))
