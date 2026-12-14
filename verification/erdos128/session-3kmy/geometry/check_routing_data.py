#!/usr/bin/env python3
"""Finite-data sanity check for one immutable Lean source tree. NOT A LEAN PROOF.

Only the explicitly checked numeric/vector/list grammar is interpreted. No Lean
compiler, kernel, tactic, generated proof, repository mutation, or network runs.
"""
from __future__ import annotations
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

SOURCE = "a566d2f8ce0a2c83cfb3bdc16dc7d767861f9971"
TREE = "152d47f6394e2304697e8acb77f9ac50963857bf"
MANIFEST = "verification/erdos128/session-3kmy/geometry/source-manifest.json"
SESSION = "sess-20261214-0602-3kmy"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def binding(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}


def canonical_hash(value):
    return hashlib.sha256(json.dumps(value, separators=(",", ":"), sort_keys=True).encode()).hexdigest()


def norm(text):
    return " ".join(text.split())


def git(repo, *args):
    result = subprocess.run(["git", "--no-replace-objects", *args], cwd=repo,
                            capture_output=True, check=True, timeout=60)
    return result.stdout


def unique_line(source, name):
    matches = re.findall(r"(?m)^def\s+" + re.escape(name) + r"\b[^\n]*$", source)
    require(len(matches) == 1, "Missing, duplicate or multiline definition: " + name)
    require(len(re.findall(r"\bdef\s+" + re.escape(name) + r"\b", source)) == 1,
            "Unparsed definition form: " + name)
    return matches[0]


def checked_definition(source, begin, end, expected):
    require(source.count(begin) == 1 and source.count(end) == 1,
            "Semantic definition delimiter changed: " + begin)
    actual = source[source.index(begin):source.index(end)]
    require(norm(actual) == norm(expected), "Modeled semantics changed: " + begin)
    return {"normalized_definition": norm(actual), **binding(actual.encode())}


class LiteralParser:
    """Closed grammar: ![...], #[...], [...], decimal integers, outNNN refs."""
    token = re.compile(r"\s*(!\[|#\[|\[|\]|,|out[0-9]{3}|-?[0-9]+)")

    def __init__(self, text):
        self.tokens = []
        offset = 0
        while offset < len(text):
            if not text[offset:].strip():
                break
            match = self.token.match(text, offset)
            require(match is not None, "Unparsed literal syntax near " + repr(text[offset:offset + 60]))
            self.tokens.append(match[1])
            offset = match.end()
        self.pos = 0

    def parse(self):
        value = self.value()
        require(self.pos == len(self.tokens), "Trailing literal syntax")
        return value

    def value(self):
        require(self.pos < len(self.tokens), "Unexpected end of literal")
        token = self.tokens[self.pos]
        self.pos += 1
        if token in {"![", "#[", "["}:
            result = []
            if self.pos < len(self.tokens) and self.tokens[self.pos] == "]":
                self.pos += 1
                return token, result
            while True:
                result.append(self.value())
                require(self.pos < len(self.tokens), "Unclosed literal")
                separator = self.tokens[self.pos]
                self.pos += 1
                if separator == "]":
                    break
                require(separator == ",", "Invalid literal separator")
            return token, result
        if re.fullmatch(r"-?[0-9]+", token):
            return int(token)
        require(re.fullmatch(r"out[0-9]{3}", token) is not None, "Unexpected literal token")
        return token


def literal(text, kind):
    parsed = LiteralParser(text).parse()
    require(isinstance(parsed, tuple) and parsed[0] == kind, "Changed literal container")
    return parsed[1]


def matrix(text, outer, row_count, width, low=None, high=None):
    rows = literal(text, outer)
    require(len(rows) == row_count, "Wrong matrix row count")
    values = []
    for row in rows:
        require(isinstance(row, tuple) and row[0] == "![", "Non-vector matrix row")
        data = row[1]
        require(len(data) == width and all(type(x) is int for x in data), "Wrong matrix row shape")
        require(low is None or all(x >= low for x in data), "Matrix entry below range")
        require(high is None or all(x < high for x in data), "Matrix entry above range")
        values.append(data)
    return values


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repository", required=True)
    parser.add_argument("--report", default=str(Path(__file__).with_name("routing-data-report.json")))
    args = parser.parse_args()
    repo = Path(args.repository).resolve()
    require(git(repo, "rev-parse", SOURCE + "^{commit}").decode().strip() == SOURCE, "Source commit changed")
    require(git(repo, "rev-parse", SOURCE + "^{tree}").decode().strip() == TREE, "Source tree changed")
    raw_manifest = git(repo, "show", SOURCE + ":" + MANIFEST)
    manifest = json.loads(raw_manifest)
    entries = manifest["modules"] + [manifest["contract"]]
    require(len(entries) == len({entry["module"] for entry in entries}) == 58, "Wrong geometry manifest coverage")
    sources, source_bindings = {}, []
    for entry in entries:
        path = entry["path"]
        require(path.startswith("lemmas/E128Session3kmy/Geometry/") and ".." not in Path(path).parts,
                "Unexpected geometry source path")
        raw = git(repo, "show", SOURCE + ":" + path)
        actual = binding(raw)
        require(all(actual[key] == entry[key] for key in actual), "Source binding mismatch: " + path)
        sources[entry["module"]] = raw.decode("utf-8")
        source_bindings.append({"module": entry["module"], "path": path, **actual})

    semantics = {}
    semantics["MeshNodes.output"] = checked_definition(sources["MeshNodes"], "def output ", "def Located ", """
def output {c : ℕ} (apex : U) (families : Fin c → List (List U)) : List (List U) :=
  (List.ofFn families).flatten.map fun vs => apex :: vs
""")
    semantics["RouterFinal.links"] = checked_definition(sources["RouterFinal"], "def links ", "theorem links_sound ", """
def links {U K : Type*} [DecidableEq U] {n : ℕ} (archived : K → Fin n → U) :
    List (List U) → List K → Bool
  | [], [] => true
  | vs :: rest, k :: ks =>
      vs.all (fun u => decide (u ∈ List.ofFn (archived k))) && links archived rest ks
  | _, _ => false
""")
    archive = sources["ArchivedMesh"]
    for name, size in (("X", 10), ("U", 78), ("H", 24)):
        matches = re.findall(r"(?m)^abbrev\s+" + name + r"\b[^\n]*$", archive)
        require(len(matches) == 1 and norm(matches[0]) == f"abbrev {name} := Fin {size}", "Archived type changed")
    archived_line = unique_line(archive, "archived")
    require(norm(archived_line) == "def archived (k : Fin 1006) : X → U := cellArray[k.val]!", "Archived lookup semantics changed")
    semantics["ArchivedMesh.archived"] = {"normalized_definition": norm(archived_line), **binding(archived_line.encode())}
    vertices_line = unique_line(archive, "vertices")
    require(vertices_line.startswith("def vertices : U → X → ℤ := "), "Vertex table type changed")
    vertices = matrix(vertices_line.split(":=", 1)[1], "![", 78, 10, low=0)
    require(all(sum(row) == 60 for row in vertices), "Vertex mass differs from 60")
    rows_line = unique_line(archive, "rows")
    require(rows_line.startswith("def rows : H → X → ℤ := "), "Inequality table type changed")
    inequalities = matrix(rows_line.split(":=", 1)[1], "![", 24, 10)
    cells_line = unique_line(archive, "cellArray")
    require(cells_line.startswith("def cellArray : Array (X → U) := "), "Archived cell array type changed")
    cells = matrix(cells_line.split(":=", 1)[1], "#[", 1006, 10, low=0, high=78)
    require(all(len(set(row)) == 10 for row in cells), "Repeated vertex in archived cell")
    require(len({tuple(row) for row in cells}) == 1006, "Duplicate archived cell")

    bases, children, nodes = {}, {}, {}
    routing_sources = {}
    seen_declarations = set()
    for module, source in sources.items():
        broad = re.findall(r"\bdef\s+((?:basis|children|out)[0-9]+)\b", source)
        if not broad:
            continue
        require(re.fullmatch(r"FaceLayer[1-9]Part[0-9]{2}", module) is not None, "Routing definitions outside generated module")
        require(source.count("namespace W160ConcreteFan") == 1 and source.count("end W160ConcreteFan") == 1,
                "Generated routing namespace changed")
        lines = re.findall(r"(?m)^def\s+((?:basis|children|out)[0-9]+)\b[^\n]*$", source)
        require(Counter(lines) == Counter(broad), "An unparsed routing definition is present")
        for name in broad:
            require(name not in seen_declarations and re.fullmatch(r"(?:basis|children|out)[0-9]{3}", name), "Duplicate/noncanonical routing identifier")
            seen_declarations.add(name)
            line = unique_line(source, name)
            index = int(name[-3:])
            routing_sources[index] = module
            if name.startswith("basis"):
                match = re.fullmatch(r"def basis([0-9]{3}) : Fin ([0-9]+) → U := (.+)", line)
                require(match is not None, "Unparsed basis definition: " + name)
                data = literal(match[3], "![")
                require(len(data) == int(match[2]) and all(type(x) is int and 0 <= x < 78 for x in data), "Basis size/range mismatch")
                require(len(set(data)) == len(data), "Repeated basis vertex")
                bases[index] = data
            elif name.startswith("children"):
                match = re.fullmatch(r"def children([0-9]{3}) : Fin ([0-9]+) → List \(List U\) := (.+)", line)
                require(match is not None, "Unparsed children definition: " + name)
                data = literal(match[3], "![")
                require(len(data) == int(match[2]) and len(data) > 0 and all(isinstance(x, str) and re.fullmatch(r"out[0-9]{3}", x) for x in data), "Child vector size/reference mismatch")
                children[index] = [int(x[3:]) for x in data]
            else:
                match = re.fullmatch(r"def out([0-9]{3}) : List \(List U\) := \[List.ofFn basis([0-9]{3})\]", line)
                if match:
                    require(index == int(match[2]), "Leaf references a different basis")
                    nodes[index] = {"kind": "leaf"}
                else:
                    match = re.fullmatch(r"def out([0-9]{3}) : List \(List U\) := output \(([0-9]+) : U\) children([0-9]{3})", line)
                    require(match is not None, "Unparsed output definition: " + name)
                    require(index == int(match[3]) and 0 <= int(match[2]) < 78, "Branch reference/apex out of range")
                    nodes[index] = {"kind": "branch", "apex": int(match[2])}
    require(set(nodes) == set(bases) == set(range(885)), "Output/basis identifiers are not exactly 000..884")
    require(set(children) == {index for index, node in nodes.items() if node["kind"] == "branch"}, "Orphan or missing child definitions")
    require(all(child in nodes and child < parent for parent, refs in children.items() for child in refs), "Missing, forward, or cyclic child reference")
    colors, expanded, depths = {}, {}, {}

    def expand(index):
        require(colors.get(index) != 1, "Cycle in routing graph")
        if colors.get(index) == 2:
            return expanded[index]
        colors[index] = 1
        node = nodes[index]
        if node["kind"] == "leaf":
            result = [tuple(bases[index])]
            depths[index] = 0
        else:
            result = [(node["apex"],) + row for child in children[index] for row in expand(child)]
            depths[index] = 1 + max(depths[child] for child in children[index])
        require(all(len(row) == len(bases[index]) and len(set(row)) == len(row) for row in result), "Node output dimension or distinctness mismatch")
        expanded[index] = result
        colors[index] = 2
        return result

    for index in sorted(nodes):
        expand(index)
    heavy = sources["HeavyMesh"]
    assignment_line = unique_line(heavy, "assignments")
    match = re.fullmatch(r"def assignments : List \(Fin 1006\) := (.+)\.toList", assignment_line)
    require(match is not None, "Assignment list semantics changed")
    assignments = literal(match[1], "#[")
    require(all(type(x) is int and 0 <= x < 1006 for x in assignments), "Assignment Fin value outside range")
    require(sorted(assignments) == list(range(1006)), "Assignments are not a permutation of 0..1005")
    linked = re.findall(r"(?m)^theorem linked\b[^\n]*$", heavy)
    require(len(linked) == 1 and linked[0] == "theorem linked : W160RouterFinal.links archived out884 assignments = true := by decide +kernel", "Linked theorem expression changed")
    top = expanded[884]
    require(len(top) == len(assignments) == len(cells) == 1006, "Top/assignment/archive lengths disagree")
    obligations = 0
    for row_index, (row, cell_index) in enumerate(zip(top, assignments)):
        require(len(row) == 10, "Top row length is not 10")
        for vertex in row:
            require(vertex in cells[cell_index], f"Membership failed at output row {row_index}, cell {cell_index}, vertex {vertex}")
            obligations += 1
        require(set(row) == set(cells[cell_index]), "Assigned cell differs as a vertex set")
    require(obligations == 10060, "Wrong membership obligation count")
    require(len({tuple(sorted(row)) for row in top}) == 1006, "Duplicate top output simplex")
    offset, partitions = 0, []
    for child in children[884]:
        count = len(expanded[child])
        segment = [(nodes[884]["apex"],) + row for row in expanded[child]]
        require(top[offset:offset + count] == segment, "Top-child flatten order mismatch")
        partitions.append({"child": f"out{child:03}", "row_start_inclusive": offset,
            "row_end_exclusive": offset + count, "row_count": count,
            "membership_obligations": count * 10,
            "output_rows_sha256": canonical_hash(segment),
            "assignment_slice_sha256": canonical_hash(assignments[offset:offset + count])})
        offset += count
    require(offset == 1006, "Partition boundaries do not cover the top output")
    reachable = set()
    def visit(index):
        if index not in reachable:
            reachable.add(index)
            for child in children.get(index, []):
                visit(child)
    visit(884)
    report = {
        "schema_version": 1, "status": "PYTHON_FINITE_DATA_CHECK_PASSED_NOT_LEAN_PROOF",
        "session_id": SESSION, "source_commit": SOURCE, "source_tree": TREE,
        "source_manifest": {"path": MANIFEST, **binding(raw_manifest)},
        "checker": {"filename": Path(__file__).name, **binding(Path(__file__).read_bytes())},
        "python_version": sys.version.split()[0], "source_bindings": source_bindings,
        "modeled_semantics": semantics,
        "grammar_scope": "Only literal finite numeric vectors/arrays, outNNN child vectors, singleton List.ofFn leaves, and the exact checked MeshNodes.output/archived/RouterFinal.links definitions are interpreted. Other Lean proofs are not executed or modeled.",
        "generated_output_definitions": len(nodes), "basis_definitions": len(bases),
        "leaf_definitions": sum(node["kind"] == "leaf" for node in nodes.values()),
        "branch_definitions": len(children), "acyclic": True, "strictly_decreasing_child_ids": True,
        "reachable_output_definitions": len(reachable), "maximum_branch_depth": max(depths.values()),
        "vertices": {"count": 78, "dimension": 10, "all_nonnegative": True, "all_mass_60": True,
                     "sha256": canonical_hash(vertices)},
        "inequality_rows": {"count": 24, "dimension": 10, "sha256": canonical_hash(inequalities)},
        "archived_cells": {"count": 1006, "width": 10, "all_distinct_vertices": True,
                           "all_unique_cells": True, "sha256": canonical_hash(cells)},
        "assignments": {"count": 1006, "permutation_range": [0, 1006], "sha256": canonical_hash(assignments)},
        "top_output": {"node": "out884", "apex": nodes[884]["apex"], "row_count": 1006,
                       "row_width": 10, "all_unique_vertex_sets": True, "sha256": canonical_hash(top)},
        "membership_obligations_checked": obligations, "membership_failures": 0,
        "assigned_cells_equal_as_vertex_sets": True,
        "possible_future_top_child_partitions": partitions,
        "partition_prefix_boundaries": [0] + [part["row_end_exclusive"] for part in partitions],
        "node_counts": [{"node": f"out{index:03}", "source_module": routing_sources[index],
                         "kind": nodes[index]["kind"], "width": len(bases[index]),
                         "rows": len(expanded[index]), "branch_depth": depths[index],
                         "children": [f"out{child:03}" for child in children.get(index, [])]}
                        for index in sorted(nodes)],
        "limitations": "NOT A LEAN PROOF. This does not establish Lean elaboration, kernel acceptance, span/cone soundness, a sparse-half donor, or a registered theorem. Partition boundaries are a debugging aid for possible future Lean chunking; no Lean source has been changed.",
        "lean_executed": False, "lean_proof_produced": False, "proof_sources_modified": False,
        "git_refs_modified": False,
        "reproduce": "python3 -I check_routing_data.py --repository <math-work-checkout> --report routing-data-report.json",
    }
    destination = Path(args.report)
    destination.parent.mkdir(parents=True, exist_ok=True)
    destination.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(json.dumps({"status": report["status"], "output_definitions": len(nodes),
        "top_rows": len(top), "membership_obligations": obligations,
        "top_children": [part["child"] for part in partitions],
        "top_child_sizes": [part["row_count"] for part in partitions],
        "prefix_boundaries": report["partition_prefix_boundaries"],
        "report": str(destination), "report_binding": binding(destination.read_bytes())}))


if __name__ == "__main__":
    main()
