"""Recover the kernel dependency graph and construct a testable one-file affine proof.

Input is the complete dependency collector's research ZIP. Unowned top-level commands
are retained. The emitted source is a candidate until independently compiled.
"""
import argparse
from collections import Counter, defaultdict
import hashlib
import json
from pathlib import Path
import re
from zipfile import ZipFile

MODULES = ("W29MonicCount", "W29Bertini", "W29AffineChart", "probe")
TOP = "ProfiniteDomain.PointBounds.exists_affine_point_threshold_of_transcendental"
MARKER = "W29_DEPENDENCY_GRAPH "
INSTRUMENTATION = "\nopen Lean Elab Command in\nrun_cmd do\n  -- The checker has just elaborated"


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def without_comments(source):
    """Remove nested Lean comments, preserving line boundaries and token separation."""
    result = []
    i = 0
    depth = 0
    while i < len(source):
        pair = source[i:i + 2]
        if depth:
            if pair == "/-":
                depth += 1
                i += 2
            elif pair == "-/":
                depth -= 1
                i += 2
            else:
                if source[i] == "\n":
                    result.append("\n")
                i += 1
        elif pair == "/-":
            result.append(" ")
            depth = 1
            i += 2
        elif pair == "--":
            end = source.find("\n", i)
            i = len(source) if end < 0 else end
        elif source[i] == '"':
            start = i
            i += 1
            while i < len(source):
                if source[i] == "\\":
                    i += 2
                elif source[i] == '"':
                    i += 1
                    break
                else:
                    i += 1
            result.append(source[start:i])
        else:
            result.append(source[i])
            i += 1
    if depth:
        raise ValueError("Unterminated block comment")
    return "".join(result)


def extract(receipt):
    graph = {}
    by_module = {}
    sources = {}
    request = json.loads(receipt.read("probe_request.json"))
    source_hashes = {**request["research_modules"], "probe.lean": request["source_sha256"]}
    for m in MODULES:
        file = m + ".lean"
        data = receipt.read(file)
        if sha256(data) != source_hashes[file]:
            raise ValueError("Source identity mismatch: " + file)
        source, marker, _ = data.decode().partition(INSTRUMENTATION)
        if not marker:
            raise ValueError("Missing trace delimiter: " + file)
        sources[m] = source
    for line in receipt.read("research-lean.stdout.log").splitlines():
        record = json.loads(line)
        if record.get("severity") == "error":
            raise ValueError("Compiler error during dependency capture")
        data = record.get("data", "")
        if not data.startswith(MARKER):
            continue
        report = json.loads(data.removeprefix(MARKER))
        module = report["module"]
        if module not in MODULES or module in by_module:
            raise ValueError("Unexpected/repeated module: " + module)
        by_module[module] = report["rows"]
        for row in report["rows"]:
            name = row["name"]
            if name in graph:
                raise ValueError("Repeated Lean declaration: " + name)
            graph[name] = dict(module=module, **row)
    if set(by_module) != set(MODULES):
        raise ValueError("Incomplete set of kernel dependency reports")
    return graph, sources


def reachable(graph, roots):
    visited = set()
    pending = list(roots)
    external = set()
    while pending:
        name = pending.pop()
        if name in visited:
            continue
        if name not in graph:
            external.add(name)
            continue
        visited.add(name)
        pending.extend(graph[name]["dependencies"])
    return visited, external


def group_ranges(graph, used):
    """Group generated declarations by their underlying source command."""
    available = defaultdict(dict)
    for name, row in graph.items():
        if row["source"]:
            available[row["module"]][name] = tuple(row["source"][:4])
    owner = {}
    unresolved = []
    for name,row in graph.items():
        module = row["module"]
        stem = name
        while stem:
            if stem in available[module]:
                owner[name] = available[module][stem]
                break
            stem = stem.rpartition(".")[0]
        if name in used and name not in owner:
            unresolved.append(name)
    intervals = defaultdict(lambda: defaultdict(set))
    for name, interval in owner.items():
        intervals[graph[name]["module"]][interval].add(name)
    return intervals, unresolved


def prune_module(source, intervals, used, keep_all):
    lines = source.splitlines(keepends=True)
    starts = [0]
    for line in lines:
        starts.append(starts[-1] + len(line))
    index = lambda row, col: starts[row - 1] + col
    spans = sorted((index(a,b), index(c,d), bool(names & used))
                    for (a,b,c,d), names in intervals.items())
    # Closed mutually-generated declarations and overlapping source spans are
    # indivisible. A live subdeclaration keeps its whole enclosing command.
    clusters = []
    for start, end, live in spans:
        if clusters and start < clusters[-1][1]:
            a, b, current = clusters.pop()
            clusters.append((a,max(b,end),current or live))
        else:
            clusters.append((start,end,live))
    discarded = []
    if not keep_all:
        for start,end,live in clusters:
            if not live:
                discarded.append((start,end))
    fragments = []
    last = 0
    for start,end in discarded:
        fragments.append(source[last:start])
        fragments.append("\n")
        last = end
    fragments.append(source[last:])
    body = without_comments("".join(fragments))
    lines = [line.rstrip() for line in body.splitlines()
             if line.strip() and not line.startswith(("import ", "#print axioms "))]
    return "\n".join(lines) + "\n", len(clusters), len(discarded)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compact-layout", action="store_true",
                        help="Use one space per two-space indentation level and omit the space after commas")
    parser.add_argument("receipt", type=Path)
    parser.add_argument("out", type=Path)
    parser.add_argument("--keep", action="append", default=[], metavar="DECLARATION",
                        help="Retain a declaration needed during proof elaboration and its kernel dependencies")
    args = parser.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    with ZipFile(args.receipt) as z:
        result = json.loads(z.read("probe-result.json"))
        if result.get("compiler_exit_code") != 0:
            raise ValueError("Dependency run did not finish successfully")
        graph, sources = extract(z)
    for name in args.keep:
        if name not in graph:
            raise ValueError("Unknown elaboration support declaration: " + name)
    used, external = reachable(graph, [TOP, *args.keep])
    ranges, unresolved = group_ranges(graph, used)
    records = {}
    pieces = ["import OMAStatements.S_mo_361229\n"
              "-- Portions adapted from AxiomMath/Stacks at 012108f61d7f92a6ffc35ec3f263b6da5d438125 (Apache-2.0).\n"]
    for m in MODULES:
        unmapped = [n for n in unresolved if graph[n]["module"] == m]
        body, groups, dropped = prune_module(sources[m], ranges[m], used, bool(unmapped))
        pieces.extend(("section", body, "end"))
        records[m] = dict(source_bytes=len(sources[m].encode()), pruned_body_bytes=len(body.encode()),
                          range_groups=groups, removed_groups=dropped, retained_whole_because_unlocated=unmapped)
    text = "\n".join(pieces)
    if args.compact_layout:
        compact = []
        for line in text.splitlines():
            spaces = len(line) - len(line.lstrip(" "))
            if spaces % 2:
                raise ValueError("Expected two-space indentation before compact layout")
            compact.append(" " * (spaces // 2) + line[spaces:].replace(", ", ","))
        text = "\n".join(compact) + "\n"
    candidate = text.encode()
    (args.out / "AffinePointThreshold.lean").write_bytes(candidate)
    summary = dict(root=TOP, compact_layout=args.compact_layout, elaboration_support=args.keep, evidence_run=result["github_run_id"], evidence_sha=result["github_sha"],
                   total_declarations=len(graph), reachable_declarations=len(used),
                   reachable_by_module=dict(Counter(graph[n]["module"] for n in used)),
                   unresolved_referenced_names=sorted(external), modules=records,
                   candidate_bytes=len(candidate), candidate_sha256=sha256(candidate),
                   candidate_compiled=False)
    (args.out / "dependency_graph.json").write_text(json.dumps(dict(root=TOP,
        declarations=graph, reachable=sorted(used)), ensure_ascii=False, separators=(",",":")) + "\n")
    (args.out / "pruning_summary.json").write_text(json.dumps(summary, ensure_ascii=False, indent=2) + "\n")
    print(json.dumps({k:v for k,v in summary.items() if k != "modules"}, ensure_ascii=False))


if __name__ == "__main__":
    main()
