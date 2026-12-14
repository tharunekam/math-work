#!/usr/bin/env python3
"""Generate an inert same-file HeavyMesh finite-link candidate. NO LEAN RUN.

Inputs are immutable source411 plus its exact source manifest and closed grammar
parser. Only finite-link helper declarations and eleven private proof bodies are
added/replaced. The original unconditional linked and heavy_mesh are retained.
"""
from __future__ import annotations
import argparse
from collections import Counter
import copy
import difflib
import hashlib
import importlib.util
import json
from pathlib import Path
import re

SOURCE = "411383407e561f496c539e034d7542f10d30d556"
TREE = "a0b90431c2d1374cdb21fc1510a58064c754904c"
MANIFEST = "verification/erdos128/session-3kmy/geometry/source-manifest.json"
PARSER_SHA256 = "b795c19fc985baafebe81d1927f99c49a908e25d70c953d9b98aa93a2092451a"
SESSION = "sess-20261214-0602-3kmy"
BLOCK_SIZE = 16
CHUNKS = [(878, [29]), (879, [29]), (880, [29]), (881, [29]), (882, [29]),
          (864, [29, 30]), (866, [29, 30]), (869, [29, 30]),
          (875, [29, 30]), (876, [29, 30]), (877, [29, 30])]
EXPECTED_COUNTS = [186, 174, 177, 12, 12, 80, 121, 69, 9, 5, 161]


def vec(xs):
    return "![" + ", ".join(map(str, xs)) + "]"


def row_name(index):
    return f"linkedRow{index:04d}_3kmy"


def member_name(index):
    return f"linkedRow{index:04d}_members_3kmy"


def cons_chain(records, indent=2):
    head = "linked_cons_of_members_3kmy archived " + member_name(records[0]["row_index"])
    if len(records) == 1:
        return head + " rfl"
    return head + "\n" + " " * (indent + 2) + "(" + cons_chain(records[1:], indent + 2) + ")"


def append_chain(names, indent=2):
    if len(names) == 1:
        return names[0]
    return ("W160RouterFinal.links_append archived " + names[0] + "\n" +
            " " * (indent + 2) + "(" + append_chain(names[1:], indent + 2) + ")")


def row_declarations(record):
    i, key = record["row_index"], record["assignment"]
    return f"""
/-- Exact archived cell for routing row {i}; opaque before any column proof. -/
private theorem linkedCell{key:04d}_eq_3kmy :
    archived ({key} : Fin 1006) = ({vec(record['archived_cell'])} : X → U) := by
  rfl

private def {row_name(i)} : Fin 10 → U := {vec(record['row'])}
private def linkedColumns{i:04d}_3kmy : Fin 10 → X := {vec(record['columns'])}

private theorem {member_name(i)} :
    ∀ u ∈ List.ofFn {row_name(i)}, u ∈ List.ofFn (archived ({key} : Fin 1006)) := by
  apply linked_members_of_columns_3kmy archived ({key} : Fin 1006)
    {row_name(i)} linkedColumns{i:04d}_3kmy
  intro i
  rw [linkedCell{key:04d}_eq_3kmy]
  fin_cases i <;> rfl
"""


def rows_literal(records):
    return "[" + ", ".join("List.ofFn " + row_name(r["row_index"]) for r in records) + "]"


def keys_literal(records):
    return "[" + ",".join(str(r["assignment"]) for r in records) + "]"


def explicit_cons_proof(records, rows_name, keys_name):
    output = "  rewrite [" + rows_name + ", " + keys_name + "]\n"
    n = len(records)
    output += (f"  have tail{n} : W160RouterFinal.links archived "
               "([] : List (List U)) ([] : List (Fin 1006)) = true := by\n    rfl\n")
    for j in range(n - 1, -1, -1):
        row = records[j]
        rest = records[j + 1:]
        output += (f"  have tail{j} : W160RouterFinal.links archived\n      " +
                   rows_literal(records[j:]) + "\n      (" + keys_literal(records[j:]) +
                   " : List (Fin 1006)) = true := by\n")
        output += ("    exact linked_cons_of_members_3kmy\n"
                   "      (U := U) (K := Fin 1006) (n := 10) (archived := archived)\n"
                   "      (vs := List.ofFn " + row_name(row["row_index"]) + ")\n"
                   "      (rest := " + rows_literal(rest) + ")\n"
                   f"      (k := {row['assignment']}) (ks := " + keys_literal(rest) + ")\n"
                   "      (head := " + member_name(row["row_index"]) + f") (tail := tail{j+1})\n")
    output += "  exact tail0\n"
    return output


def right_nested(names):
    """Lean ++ is left-associative; emit every intended tail association explicitly."""
    assert names
    if len(names) == 1:
        return names[0]
    return "(" + names[0] + " ++ " + right_nested(names[1:]) + ")"


def explicit_append_proof(rows_names, keys_names, proofs):
    assert len(rows_names) == len(keys_names) == len(proofs) > 0
    n = len(proofs)
    output = (f"  have merged{n-1} : W160RouterFinal.links archived " + rows_names[-1] +
              " " + keys_names[-1] + " = true :=\n    " + proofs[-1] + "\n")
    for j in range(n - 2, -1, -1):
        rest_rows = right_nested(rows_names[j + 1:])
        rest_keys = right_nested(keys_names[j + 1:])
        output += (f"  have merged{j} : W160RouterFinal.links archived\n      (" +
                   right_nested(rows_names[j:]) + ")\n      (" +
                   right_nested(keys_names[j:]) + ") = true := by\n")
        output += ("    exact W160RouterFinal.links_append\n"
                   "      (U := U) (K := Fin 1006) (n := 10) (archived := archived)\n"
                   "      (xs := " + rows_names[j] + ") (ys := " + rest_rows + ")\n"
                   "      (ks := " + keys_names[j] + ") (ls := " + rest_keys + ")\n"
                   "      (hxs := " + proofs[j] + f") (hys := merged{j+1})\n")
    return output + "  exact merged0\n"


def replacement_chunk_structure(original):
    """Analogy-based source repair; no full out884 Lean receipt is claimed."""
    start = original.index("private theorem out884_chunks_3kmy :")
    stop = original.index("\ntheorem linked :", start)
    old = original[start:stop]
    flatten = "simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.map_append]"
    flatten_repaired = "simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.map_append, List.append_assoc]"
    mapped = "simp only [List.map_append, List.map_map]"
    mapped_repaired = "simp only [List.map_append, List.map_map, Function.comp_def, List.append_assoc]"
    assert old.count(flatten) == 2 and old.count(mapped) == 1
    new = old.replace(flatten, flatten_repaired).replace(mapped, mapped_repaired)
    assert new[:new.index(":= by")] == old[:old.index(":= by")]
    return old, new


def replacement_final_linked(original):
    start = original.index("theorem linked :")
    stop = original.index("\ntheorem heavy_mesh ", start)
    old = original[start:stop]
    header = old[:old.index(":= by") + len(":= by")]
    new = header + "\n  rewrite [out884_chunks_3kmy, assignments_chunks_3kmy]\n  simp only [List.append_assoc]\n"
    new += explicit_append_proof(
        [f"linkedRows{i:02d}_3kmy" for i in range(11)],
        [f"linkedKeys{i:02d}_3kmy" for i in range(11)],
        [f"linkedChunk{i:02d}_3kmy" for i in range(11)])
    assert new[:new.index(":= by")] == old[:old.index(":= by")]
    return old, new


def chunk_declarations(chunk, records):
    c = f"{chunk:02d}"
    output = "\n/- Per-row finite witnesses for original chunk " + c + ". -/\n"
    blocks = []
    for start in range(0, len(records), BLOCK_SIZE):
        group = records[start:start + BLOCK_SIZE]
        b = f"{len(blocks):02d}"
        suffix = c + "_" + b + "_3kmy"
        rows_name = "linkedBlockRows" + suffix
        keys_name = "linkedBlockKeys" + suffix
        proof_name = "linkedBlock" + suffix
        for record in group:
            output += row_declarations(record)
        output += "\nprivate def " + rows_name + " : List (List U) :=\n  [" + ",\n   ".join(
            "List.ofFn " + row_name(r["row_index"]) for r in group) + "]\n"
        # These are new local block keys, not the preserved original assignments/chunk keys.
        output += "private def " + keys_name + " : List (Fin 1006) :=\n  " + keys_literal(group) + "\n"
        output += ("private theorem " + proof_name + " :\n    W160RouterFinal.links archived " +
                   rows_name + " " + keys_name + " = true := by\n" +
                   explicit_cons_proof(group, rows_name, keys_name))
        blocks.append({"block": len(blocks), "row_start": group[0]["row_index"],
            "row_stop": group[-1]["row_index"] + 1, "rows": len(group),
            "rows_definition": rows_name, "keys_definition": keys_name,
            "theorem": proof_name})
    output += ("\n/-- Routing-only normalization; this expression contains no archived lookup. -/\n"
               "private theorem linkedRowsToBlocks" + c + "_3kmy :\n    linkedRows" + c +
               "_3kmy =\n      " + right_nested([b["rows_definition"] for b in blocks]) +
               " := by\n  rfl\n")
    output += ("\nprivate theorem linkedKeysToBlocks" + c + "_3kmy :\n    linkedKeys" + c +
               "_3kmy =\n      " + right_nested([b["keys_definition"] for b in blocks]) +
               " := by\n  rfl\n")
    output += ("\nprivate theorem linkedChunk" + c + "_3kmy :\n"
               "    W160RouterFinal.links archived linkedRows" + c + "_3kmy linkedKeys" + c +
               "_3kmy = true := by\n  rewrite [linkedRowsToBlocks" + c + "_3kmy, linkedKeysToBlocks" +
               c + "_3kmy]\n" + explicit_append_proof(
                   [b["rows_definition"] for b in blocks],
                   [b["keys_definition"] for b in blocks], [b["theorem"] for b in blocks]))
    return output, blocks


GENERIC_HELPERS = r'''
/- Structural finite-link composition; all archived lookups are proved separately. -/
private theorem linked_cons_of_members_3kmy {U K : Type*} [DecidableEq U] {n : ℕ}
    (archived : K → Fin n → U) {vs : List U} {rest : List (List U)}
    {k : K} {ks : List K}
    (head : ∀ u ∈ vs, u ∈ List.ofFn (archived k))
    (tail : W160RouterFinal.links archived rest ks = true) :
    W160RouterFinal.links archived (vs :: rest) (k :: ks) = true := by
  simpa [W160RouterFinal.links] using And.intro head tail

private theorem linked_members_of_columns_3kmy {U K : Type*} {n m : ℕ}
    (archived : K → Fin n → U) (k : K)
    (row : Fin m → U) (columns : Fin m → Fin n)
    (hcolumns : ∀ i, archived k (columns i) = row i) :
    ∀ u ∈ List.ofFn row, u ∈ List.ofFn (archived k) := by
  intro u hu
  obtain ⟨i, hi⟩ := List.mem_ofFn.mp hu
  exact List.mem_ofFn.mpr ⟨columns i, (hcolumns i).trans hi⟩

'''


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--repository", required=True)
    ap.add_argument("--parser", required=True)
    ap.add_argument("--output", default=str(Path(__file__).resolve().parent))
    args = ap.parse_args()
    parser_path = Path(args.parser).resolve()
    parser_raw = parser_path.read_bytes()
    if hashlib.sha256(parser_raw).hexdigest() != PARSER_SHA256:
        raise ValueError("Closed-grammar parser binding changed")
    spec = importlib.util.spec_from_file_location("pinned_routing_parser", parser_path)
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    repo, outdir = Path(args.repository).resolve(), Path(args.output).resolve()
    m.require(outdir.is_dir(), "Output directory must already exist")
    m.require(m.git(repo, "rev-parse", SOURCE + "^{tree}").decode().strip() == TREE,
              "Wrong immutable source tree")
    manifest_raw = m.git(repo, "show", SOURCE + ":" + MANIFEST)
    manifest = json.loads(manifest_raw)
    entries = manifest["modules"] + [manifest["contract"]]
    m.require(len(entries) == len({e["module"] for e in entries}) == 58,
              "Geometry source coverage changed")
    sources, bindings = {}, []
    for entry in entries:
        path = entry["path"]
        m.require(path.startswith("lemmas/E128Session3kmy/Geometry/") and
                  ".." not in Path(path).parts, "Unexpected source path")
        raw = m.git(repo, "show", SOURCE + ":" + path)
        actual = m.binding(raw)
        m.require(actual == {k: entry[k] for k in actual}, "Source byte binding changed")
        sources[entry["module"]] = raw.decode()
        bindings.append({"module": entry["module"], "path": path, **actual})
    semantics = {}
    semantics["MeshNodes.output"] = m.checked_definition(sources["MeshNodes"],
        "def output ", "def Located ", """
def output {c : ℕ} (apex : U) (families : Fin c → List (List U)) : List (List U) :=
  (List.ofFn families).flatten.map fun vs => apex :: vs
""")
    semantics["RouterFinal.links"] = m.checked_definition(sources["RouterFinal"],
        "def links ", "theorem links_sound ", """
def links {U K : Type*} [DecidableEq U] {n : ℕ} (archived : K → Fin n → U) :
    List (List U) → List K → Bool
  | [], [] => true
  | vs :: rest, k :: ks =>
      vs.all (fun u => decide (u ∈ List.ofFn (archived k))) && links archived rest ks
  | _, _ => false
""")
    archive = sources["ArchivedMesh"]
    for name, size in (("X", 10), ("U", 78), ("H", 24)):
        found = re.findall(r"(?m)^abbrev\s+" + name + r"\b[^\n]*$", archive)
        m.require(len(found) == 1 and m.norm(found[0]) == f"abbrev {name} := Fin {size}",
                  "Archived index type changed")
    archive_line = m.unique_line(archive, "archived")
    m.require(m.norm(archive_line) == "def archived (k : Fin 1006) : X → U := cellArray[k.val]!",
              "Archive lookup changed")
    cells_line = m.unique_line(archive, "cellArray")
    m.require(cells_line.startswith("def cellArray : Array (X → U) := "), "Cell table type changed")
    cells = m.matrix(cells_line.split(":=", 1)[1], "#[", 1006, 10, low=0, high=78)
    m.require(all(len(set(cell)) == 10 for cell in cells), "Repeated archived vertex")
    semantics["ArchivedMesh.archived"] = archive_line
    bases, children, nodes, origins = {}, {}, {}, {}
    declared = set()
    for module, source in sources.items():
        broad = re.findall(r"\bdef\s+((?:basis|children|out)[0-9]+)\b", source)
        if not broad:
            continue
        m.require(re.fullmatch(r"FaceLayer[1-9]Part[0-9]{2}", module) is not None,
                  "Routing declarations outside generated module")
        m.require(Counter(broad) == Counter(re.findall(
            r"(?m)^def\s+((?:basis|children|out)[0-9]+)\b[^\n]*$", source)),
            "Unparsed routing declaration")
        for name in broad:
            m.require(name not in declared and re.fullmatch(
                r"(?:basis|children|out)[0-9]{3}", name), "Duplicate routing declaration")
            declared.add(name)
            i, line = int(name[-3:]), m.unique_line(source, name)
            origins[i] = module
            if name.startswith("basis"):
                mat = re.fullmatch(r"def basis([0-9]{3}) : Fin ([0-9]+) → U := (.+)", line)
                m.require(mat is not None, "Unparsed basis")
                vals = m.literal(mat[3], "![")
                m.require(len(vals) == int(mat[2]) and all(type(v) is int and 0 <= v < 78 for v in vals),
                          "Invalid basis range")
                bases[i] = vals
            elif name.startswith("children"):
                mat = re.fullmatch(r"def children([0-9]{3}) : Fin ([0-9]+) → List \(List U\) := (.+)", line)
                m.require(mat is not None, "Unparsed children")
                refs = m.literal(mat[3], "![")
                m.require(len(refs) == int(mat[2]) and all(isinstance(v, str) and
                    re.fullmatch(r"out[0-9]{3}", v) for v in refs), "Invalid child references")
                children[i] = [int(v[3:]) for v in refs]
            else:
                leaf = re.fullmatch(r"def out([0-9]{3}) : List \(List U\) := \[List.ofFn basis([0-9]{3})\]", line)
                if leaf:
                    m.require(i == int(leaf[2]), "Wrong leaf basis")
                    nodes[i] = None
                else:
                    mat = re.fullmatch(r"def out([0-9]{3}) : List \(List U\) := output \(([0-9]+) : U\) children([0-9]{3})", line)
                    m.require(mat is not None and i == int(mat[3]) and 0 <= int(mat[2]) < 78,
                              "Unparsed branch")
                    nodes[i] = int(mat[2])
    m.require(set(nodes) == set(bases) == set(range(885)), "Wrong fan definition coverage")
    m.require(set(children) == {i for i, apex in nodes.items() if apex is not None},
              "Missing/orphan children")
    m.require(all(0 <= child < parent for parent, refs in children.items() for child in refs),
              "Cyclic or forward child")
    expanded = {}
    def expand(index):
        if index not in expanded:
            expanded[index] = ([bases[index]] if nodes[index] is None else
                [[nodes[index]] + row for child in children[index] for row in expand(child)])
        return expanded[index]
    top_rows = expand(884)
    m.require(len(expanded) == 885 and len(top_rows) == 1006, "Top fan does not reach expected nodes/rows")
    original = sources["HeavyMesh"]
    assignments_line = m.unique_line(original, "assignments")
    m.require(assignments_line.startswith("def assignments : List (Fin 1006) := ") and
              assignments_line.endswith(".toList"), "Assignment syntax changed")
    assignments = m.literal(assignments_line.split(":=", 1)[1].strip()[:-7], "#[")
    m.require(len(assignments) == 1006 and sorted(assignments) == list(range(1006)),
              "Assignments are not the original permutation")
    records = []
    for index, (row, key) in enumerate(zip(top_rows, assignments)):
        cell = cells[key]
        m.require(len(row) == len(set(row)) == 10 and set(row) == set(cell), "Cell membership mismatch")
        columns = [cell.index(v) for v in row]
        m.require([cell[c] for c in columns] == row, "Wrong witness direction")
        records.append({"row_index": index, "assignment": key, "row": row,
                        "archived_cell": cell, "columns": columns})
    m.require(records[0]["row"] == [29, 0, 68, 73, 5, 9, 57, 58, 59, 72] and
              records[0]["assignment"] == 436, "Changed first representative row")

    insertion_marker = "private def linkedRows00_3kmy"
    m.require(original.count(insertion_marker) == 1, "Generic insertion marker changed")
    candidate = original.replace(insertion_marker, GENERIC_HELPERS + insertion_marker, 1)
    chunks, cursor = [], 0
    for index, (node, prefix) in enumerate(CHUNKS):
        name = f"{index:02d}"
        chunk_rows = [prefix + row for row in expand(node)]
        count = len(chunk_rows)
        m.require(count == EXPECTED_COUNTS[index] and chunk_rows == top_rows[cursor:cursor + count],
                  "Chunk routing order changed")
        rowdef = re.findall(r"(?m)^private def linkedRows" + name +
            r"_3kmy : List \(List U\) :=\n  ([^\n]+)\n", original)
        expected = f"out{node}.map (fun vs => " + " :: ".join(f"({v} : U)" for v in prefix) + " :: vs)"
        m.require(len(rowdef) == 1 and rowdef[0] == expected, "Existing chunk row definition changed")
        keydef = re.findall(r"(?m)^private def linkedKeys" + name +
            r"_3kmy : List \(Fin 1006\) :=\n  (#\[[^\n]+\])\.toList\n", original)
        m.require(len(keydef) == 1 and m.literal(keydef[0], "#[") == assignments[cursor:cursor + count],
                  "Existing chunk key definition changed")
        oldproof = ("private theorem linkedChunk" + name + "_3kmy :\n"
            "    W160RouterFinal.links archived linkedRows" + name + "_3kmy linkedKeys" + name +
            "_3kmy = true := by\n  decide +kernel\n")
        m.require(candidate.count(oldproof) == 1, "Expected finite proof body changed")
        newproof, blocks = chunk_declarations(index, records[cursor:cursor + count])
        candidate = candidate.replace(oldproof, newproof, 1)
        chunks.append({"chunk": index, "output_node": node, "prefix": prefix,
            "row_start": cursor, "row_stop": cursor + count, "rows": count,
            "source_module": origins[node], "blocks": blocks})
        cursor += count
    m.require(cursor == 1006, "Incomplete row generation")
    original_structure, repaired_structure = replacement_chunk_structure(original)
    m.require(candidate.count(original_structure) == 1, "Original out884 structural proof changed unexpectedly")
    candidate = candidate.replace(original_structure, repaired_structure, 1)
    original_linked, explicit_linked = replacement_final_linked(original)
    m.require(candidate.count(original_linked) == 1, "Original linked proof changed unexpectedly")
    candidate = candidate.replace(original_linked, explicit_linked, 1)
    m.require(candidate[:candidate.index(GENERIC_HELPERS)] == original[:original.index(insertion_marker)],
              "Pre-proof source changed")
    tail_marker = "\n#print axioms linkedChunk10_3kmy\n"
    m.require(original.count(tail_marker) == candidate.count(tail_marker) == 1,
              "Final chunk marker ambiguous")
    expected_suffix = original[original.index(tail_marker):].replace(original_structure, repaired_structure, 1)
    expected_suffix = expected_suffix.replace(original_linked, explicit_linked, 1)
    m.require(candidate[candidate.index(tail_marker):] == expected_suffix,
              "Post-chunk source changed outside the three out884 structural proof sites and explicit linked body")
    endpoint_marker = "\ntheorem heavy_mesh "
    m.require(candidate[candidate.index(endpoint_marker):] == original[original.index(endpoint_marker):],
              "Original heavy_mesh endpoint changed")
    for name in ["topDen", "topNum", "assignments"]:
        m.require(m.unique_line(candidate, name) == m.unique_line(original, name), "Preserved definition changed")
    imports = lambda s: re.findall(r"(?m)^import .*$", s)
    options = lambda s: re.findall(r"(?m)^set_option .*$", s)
    m.require(imports(candidate) == imports(original) and options(candidate) == options(original),
              "Imports/options changed")
    m.require(not re.search(r"\b(?:sorry|admit|native_decide)\b|(?m:^\s*(?:unsafe\s+)?axiom\b)", candidate),
              "Unexpected proof escape")
    m.require(len(re.findall(r"(?m)^private theorem linkedCell[0-9]{4}_eq_3kmy", candidate)) == 1006,
              "Wrong archive equality count")
    m.require(len(re.findall(r"(?m)^private theorem linkedRow[0-9]{4}_members_3kmy", candidate)) == 1006,
              "Wrong membership theorem count")
    lean_path = outdir / "HeavyMesh.lean"
    lean_path.write_text(candidate)
    patch_path = outdir / "HeavyMesh.patch"
    patch_path.write_text("".join(difflib.unified_diff(original.splitlines(True), candidate.splitlines(True),
        fromfile="source411/HeavyMesh.lean", tofile="rowwise-candidate/HeavyMesh.lean")))
    candidate_binding = m.binding(candidate.encode())
    next_manifest = copy.deepcopy(manifest)
    heavy_entry = next(e for e in next_manifest["modules"] if e["module"] == "HeavyMesh")
    heavy_entry.update(candidate_binding)
    manifest_path = outdir / "source-manifest-candidate.json"
    manifest_path.write_text(json.dumps(next_manifest, indent=2, sort_keys=True) + "\n")
    changed_modules = [old["module"] for old, new in zip(manifest["modules"], next_manifest["modules"]) if old != new]
    m.require(changed_modules == ["HeavyMesh"] and manifest["contract"] == next_manifest["contract"],
              "Manifest changed outside HeavyMesh binding")
    data = {"schema_version": 1, "kind": "E128_ALL1006_ROW_COLUMN_WITNESSES",
        "not_a_lean_proof": True, "source_commit": SOURCE, "source_tree": TREE,
        "assignment_definition": {"content": assignments_line, **m.binding(assignments_line.encode())},
        "records": records, "chunks": chunks}
    data_path = outdir / "all1006-witness-data.json"
    data_path.write_text(json.dumps(data, sort_keys=True, separators=(",", ":")) + "\n")
    report = {"schema_version": 1, "kind": "E128_EXPLICIT_RIGHT_NESTED_STRUCTURAL_REPAIR_CANDIDATE_SOURCE_REVIEW",
        "session_id": SESSION, "status": "inert_uncompiled_candidate",
        "source_commit": SOURCE, "source_tree": TREE,
        "original_manifest": {"path": MANIFEST, **m.binding(manifest_raw)},
        "closed_grammar_parser": {"path": str(parser_path), **m.binding(parser_raw)},
        "source_bindings": bindings, "modeled_semantics": semantics,
        "candidate": {"path": str(lean_path), **candidate_binding},
        "candidate_manifest": {"path": str(manifest_path), **m.binding(manifest_path.read_bytes())},
        "patch": {"path": str(patch_path), **m.binding(patch_path.read_bytes())},
        "witness_data": {"path": str(data_path), **m.binding(data_path.read_bytes())},
        "counts": {"rows": 1006, "explicit_column_witnesses": 10060,
            "archive_equalities": 1006, "membership_theorems": 1006,
            "row_vector_definitions": 1006, "column_vector_definitions": 1006,
            "chunks": 11, "blocks": sum(len(c["blocks"]) for c in chunks),
            "maximum_rows_per_block": BLOCK_SIZE, "original_geometry_sources": 58,
            "new_modules": 0, "new_unclosed_premises": 0,
            "explicit_cons_applications": 1006, "explicit_append_applications": 67,
            "typed_local_tail_certificates": 1153},
        "chunks": chunks,
        "exact_preservations": ["Original imports and all set_option commands.",
            "Entire source prefix before the first original chunk row definition, including links_append, topDen, topNum, topSpan, assignments and structural list helpers.",
            "All eleven original linkedRows/linkedKeys definitions and chunk theorem types.",
            "Original assignments_chunks, out884_chunks theorem type and unconditional linked statement remain exact. Three out884 structural proof sites are repaired by analogy; linked composition is explicit. Entire heavy_mesh declaration/body and following suffix remain byte-identical.",
            "All other57 geometry source bindings and the existing module order/counts."],
        "new_proof_strategy": ["One opaque archive-vector equality per original cell.",
            "Rewrite that equality before ten explicit finite column cases; no archive lookup remains in those case goals.",
            "Keep the same row/member proofs; use rewrite without automatic closure, fully explicit cons parameters, and typed tails in blocks of at most16 rows.",
            "Normalize each original chunk's routing-only list separately into its blocks, and prove unchanged key order by definitional equality.",
            "Apply the observed prototype append/composition normalization pattern to both original out884 htop/hlast simp sites and their final map-composition simp. This is an analogy-based repair awaiting full Lean verification.",
            "Compose chunks using explicitly parenthesized right-nested identity statements and typed tails. Normalize original final linked append expressions with List.append_assoc after rewrite, then use fully explicit append applications. Preserve all unconditional theorem types and the heavy_mesh endpoint."],
        "Lean_executions": 0, "kernel_executions": 0,
        "production_source_edits": False, "git_ref_mutations": False,
        "pending": ["Exact four-row prefixes passed; the remaining complete-prototype composition still lacks acceptance. Preserve this generator as inert pending that outcome.",
            "Strict Lean compilation, independent kernel replay, exact endpoint guards and recursive standard-only axiom checks.",
            "Actual resource/time outcome of1006 small row proofs and routing-only normalization.",
            "Commit/source freeze and complete full verifier if this inert candidate is selected by the owner."]}
    report_path = outdir / "candidate-review.json"
    report_path.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(json.dumps({"candidate": candidate_binding, "review": m.binding(report_path.read_bytes()),
        "counts": report["counts"], "data": m.binding(data_path.read_bytes()),
        "manifest": m.binding(manifest_path.read_bytes())}, indent=2))


if __name__ == "__main__":
    main()
