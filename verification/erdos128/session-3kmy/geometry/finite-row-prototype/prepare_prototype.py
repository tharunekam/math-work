#!/usr/bin/env python3
"""Prepare a small UNCOMPILED Lean prototype from immutable, bound fan data.

No Lean execution, git mutation, proof-source edit, network call or activation.
The first four rows are emitted as proof terms; the complete first branch is
recorded as data and as a conditional assembly lemma with four remaining children.
"""
from __future__ import annotations
import argparse
from collections import Counter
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


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--repository", required=True)
    ap.add_argument("--parser", required=True)
    ap.add_argument("--output", default=str(Path(__file__).resolve().parent))
    args = ap.parse_args()
    parser_path = Path(args.parser).resolve()
    parser_raw = parser_path.read_bytes()
    if hashlib.sha256(parser_raw).hexdigest() != PARSER_SHA256:
        raise ValueError("Pinned closed-grammar parser changed")
    spec = importlib.util.spec_from_file_location("pinned_routing_parser", parser_path)
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    repo, output = Path(args.repository).resolve(), Path(args.output).resolve()
    m.require(output.is_dir(), "Output directory must already exist")
    m.require(m.git(repo, "rev-parse", SOURCE + "^{tree}").decode().strip() == TREE,
              "Wrong immutable source tree")
    manifest_raw = m.git(repo, "show", SOURCE + ":" + MANIFEST)
    manifest = json.loads(manifest_raw)
    entries = manifest["modules"] + [manifest["contract"]]
    m.require(len(entries) == len({e["module"] for e in entries}) == 58,
              "Unexpected geometry source coverage")
    sources, bindings = {}, []
    for entry in entries:
        path = entry["path"]
        m.require(path.startswith("lemmas/E128Session3kmy/Geometry/") and
                  ".." not in Path(path).parts, "Unexpected source path")
        raw = m.git(repo, "show", SOURCE + ":" + path)
        actual = m.binding(raw)
        m.require(actual == {k: entry[k] for k in actual}, "Source binding changed: " + path)
        sources[entry["module"]] = raw.decode("utf-8")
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
    m.require(m.norm(archive_line) ==
              "def archived (k : Fin 1006) : X → U := cellArray[k.val]!",
              "Archived lookup semantics changed")
    semantics["ArchivedMesh.archived"] = archive_line
    cells_line = m.unique_line(archive, "cellArray")
    m.require(cells_line.startswith("def cellArray : Array (X → U) := "),
              "Archived cell array type changed")
    cells = m.matrix(cells_line.split(":=", 1)[1], "#[", 1006, 10, low=0, high=78)
    m.require(all(len(set(cell)) == 10 for cell in cells), "Repeated archived vertex")

    bases, children, nodes, origins = {}, {}, {}, {}
    declared = set()
    for module, source in sources.items():
        broad = re.findall(r"\bdef\s+((?:basis|children|out)[0-9]+)\b", source)
        if not broad:
            continue
        m.require(re.fullmatch(r"FaceLayer[1-9]Part[0-9]{2}", module) is not None,
                  "Routing declarations outside generated modules")
        m.require(Counter(broad) == Counter(re.findall(
            r"(?m)^def\s+((?:basis|children|out)[0-9]+)\b[^\n]*$", source)),
            "Unparsed routing definition")
        for name in broad:
            m.require(name not in declared and re.fullmatch(
                r"(?:basis|children|out)[0-9]{3}", name), "Duplicate routing definition")
            declared.add(name)
            i, line = int(name[-3:]), m.unique_line(source, name)
            origins[i] = module
            if name.startswith("basis"):
                match = re.fullmatch(r"def basis([0-9]{3}) : Fin ([0-9]+) → U := (.+)", line)
                m.require(match is not None, "Unparsed basis")
                values = m.literal(match[3], "![")
                m.require(len(values) == int(match[2]) and all(
                    type(v) is int and 0 <= v < 78 for v in values), "Basis range")
                bases[i] = values
            elif name.startswith("children"):
                match = re.fullmatch(
                    r"def children([0-9]{3}) : Fin ([0-9]+) → List \(List U\) := (.+)", line)
                m.require(match is not None, "Unparsed children")
                refs = m.literal(match[3], "![")
                m.require(len(refs) == int(match[2]) and all(isinstance(v, str) and
                    re.fullmatch(r"out[0-9]{3}", v) for v in refs), "Child references")
                children[i] = [int(v[3:]) for v in refs]
            else:
                leaf = re.fullmatch(
                    r"def out([0-9]{3}) : List \(List U\) := \[List.ofFn basis([0-9]{3})\]", line)
                if leaf:
                    m.require(i == int(leaf[2]), "Leaf basis changed")
                    nodes[i] = None
                else:
                    branch = re.fullmatch(
                        r"def out([0-9]{3}) : List \(List U\) := output \(([0-9]+) : U\) children([0-9]{3})", line)
                    m.require(branch is not None and i == int(branch[3]) and
                              0 <= int(branch[2]) < 78, "Unparsed branch")
                    nodes[i] = int(branch[2])
    m.require(set(nodes) == set(bases) == set(range(885)), "Incomplete generated graph")
    m.require(set(children) == {i for i, apex in nodes.items() if apex is not None},
              "Missing or orphan children")
    m.require(all(0 <= c < p for p, refs in children.items() for c in refs),
              "Forward/cyclic child reference")
    expanded = {}
    def expand(i):
        if i not in expanded:
            expanded[i] = ([bases[i]] if nodes[i] is None else
                           [[nodes[i]] + row for c in children[i] for row in expand(c)])
        return expanded[i]
    assignment_line = m.unique_line(sources["HeavyMesh"], "assignments")
    m.require(assignment_line.startswith("def assignments : List (Fin 1006) := ") and
              assignment_line.endswith(".toList"), "Assignment syntax changed")
    assignments = m.literal(assignment_line.split(":=", 1)[1].strip()[:-7], "#[")
    m.require(len(assignments) == 1006 and sorted(assignments) == list(range(1006)),
              "Assignments are not the original permutation")
    m.require(nodes[884] == 29 and children[884][0] == 878 and nodes[878] == 0 and
              children[878] == [858, 860, 862, 863, 865], "Selected branch changed")
    rows = [[29] + row for row in expand(878)]
    m.require(len(rows) == 186, "Selected branch row count changed")
    records = []
    for j, (row, key) in enumerate(zip(rows, assignments[:186])):
        cell = cells[key]
        m.require(len(row) == len(set(row)) == 10 and set(row) == set(cell),
                  "Invalid selected cell match")
        columns = [cell.index(v) for v in row]
        m.require([cell[c] for c in columns] == row, "Witness direction mismatch")
        records.append({"row_index": j, "assignment": key, "row": row,
                        "archived_cell": cell, "columns": columns})
    child_records, cursor = [], 0
    for child in children[878]:
        count = len(expand(child))
        child_records.append({"node": child, "source_module": origins[child],
            "row_count": count, "start": cursor, "stop": cursor + count,
            "keys": assignments[cursor:cursor + count]})
        cursor += count
    m.require(cursor == 186 and [c["row_count"] for c in child_records] == [4, 4, 81, 24, 73],
              "Changed child partition")
    m.require(records[0] == {"row_index": 0, "assignment": 436,
        "row": [29, 0, 68, 73, 5, 9, 57, 58, 59, 72],
        "archived_cell": [0, 5, 9, 29, 57, 58, 59, 68, 72, 73],
        "columns": [3, 0, 7, 9, 1, 2, 4, 5, 6, 8]}, "Representative row changed")

    lean = HEADER
    for row in records[:4]:
        num, key = row["row_index"], row["assignment"]
        vec = lambda xs: "![" + ", ".join(map(str, xs)) + "]"
        lean += f"""
/-- One opaque equality: archive lookup is outside all membership proofs. -/
private theorem archived{key}_eq :
    archived ({key} : Fin 1006) = ({vec(row['archived_cell'])} : X → U) := by
  rfl

private def row{num:03d} : Fin 10 → U := {vec(row['row'])}
private def columns{num:03d} : Fin 10 → X := {vec(row['columns'])}

private theorem row{num:03d}_members :
    ∀ u ∈ List.ofFn row{num:03d}, u ∈ List.ofFn (archived ({key} : Fin 1006)) := by
  apply members_of_columns archived ({key} : Fin 1006) row{num:03d} columns{num:03d}
  intro i
  rw [archived{key}_eq]
  fin_cases i <;> rfl
"""
    lean += "\n/-- Exact original assignment slices; their concatenation has 186 entries. -/\n"
    for child in child_records:
        lean += f"private def keys{child['node']} : List (Fin 1006) :=\n  #[" + ",".join(map(str, child["keys"])) + "].toList\n"
    lean += "private def keys878 : List (Fin 1006) :=\n  #[" + ",".join(map(str, assignments[:186])) + "].toList\n"
    lean += TAIL
    m.require(not re.search(r"\b(?:sorry|admit|axiom|native_decide)\b", lean),
              "Unexpected proof escape token")
    proof_path = output / "FiniteLinksPrototype3kmy.lean"
    proof_path.write_text(lean)
    data = {"schema_version": 1, "kind": "E128_FIRST186_FINITE_LINK_WITNESS_DATA",
        "not_a_lean_proof": True, "source_commit": SOURCE, "source_tree": TREE,
        "assignment_definition": {"content": assignment_line, **m.binding(assignment_line.encode())},
        "branch": 878, "outer_apex": 29, "children": child_records,
        "records": records}
    data_path = output / "first186-witness-data.json"
    data_path.write_text(json.dumps(data, indent=2, sort_keys=True) + "\n")
    report = {"schema_version": 1, "kind": "E128_FINITE_LINK_ROW_PROTOTYPE_SOURCE_REVIEW",
        "session_id": SESSION, "status": "uncompiled_local_prototype",
        "source_commit": SOURCE, "source_tree": TREE,
        "manifest": {"path": MANIFEST, **m.binding(manifest_raw)},
        "closed_grammar_parser": {"path": str(parser_path), **m.binding(parser_raw)},
        "source_bindings": bindings, "modeled_semantics": semantics,
        "generated_lean": {"path": str(proof_path), **m.binding(proof_path.read_bytes())},
        "generated_data": {"path": str(data_path), **m.binding(data_path.read_bytes())},
        "mathematical_scope": {
            "generic_helpers": ["links_cons_of_members", "links_append", "links_map_cons", "members_of_columns"],
            "closed_representative_child": 858, "closed_representative_rows": 4,
            "archived_equalities": 4, "explicit_finite_column_witnesses": 40,
            "remaining_child_hypotheses": [860, 862, 863, 865],
            "remaining_rows_under_those_hypotheses": 182,
            "target_branch": 878, "target_rows": 186,
            "original_assignments_and_linked_type": "Unchanged in source411; this module imports no HeavyMesh and does not declare a replacement linked theorem."},
        "data_only_checks": {"selected_rows": 186, "memberships": 1860,
            "witness_direction": "archived_cell[column] equals row_vertex",
            "fan_definitions": 885, "acyclic_child_references": True,
            "first_row": records[0], "child_partition": child_records},
        "generation_strategy": [
            "For each further row, emit one opaque archived(k)=literal-vector theorem, one row vector and column vector, and a membership theorem using members_of_columns plus finite column cases.",
            "The archive equality is rewritten once before finite cases; their residual goals contain only two ten-entry literals, no cellArray lookup.",
            "Compose literal rows with links_cons_of_members. Prove fan-list equals these literal rows separately by routing-only definitional normalization.",
            "Use exact children878 decomposition and links_append to combine child858/860/862/863/865 in original assignment order. links_map_cons is available for sharing ancestor prefixes structurally.",
            "If resource evidence later warrants separate modules, import RouterFinal and ArchivedMesh for per-row facts; import only FaceLayer7Part00/FaceLayer8Part00 for routing equalities. Do not import HeavyMesh from its future child modules.",
            "Keep original HeavyMesh assignments, linked statement, topSpan and heavy_mesh endpoint unchanged; replace proof bodies only after actual strict compilation and independent kernel acceptance."],
        "limitations": ["No Lean compiler or kernel was run for this prototype.",
            "The conditional branch lemma is an assembly helper, not a completed 186-row certificate and not a replacement for the original unconditional linked theorem.",
            "Only four closed rows are emitted; no new proof source/manifest/ref was changed.",
            "The resource effect of opaque archive equalities and per-row witnesses is a proposal, not a measured result."]}
    report_path = output / "prototype-review.json"
    report_path.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(json.dumps({"lean": {"path": str(proof_path), **m.binding(proof_path.read_bytes())},
        "review": {"path": str(report_path), **m.binding(report_path.read_bytes())},
        "data": {"path": str(data_path), **m.binding(data_path.read_bytes())}}, indent=2))


HEADER = r'''import RouterFinal
import FaceLayer8Part00

/-!
UNCOMPILED LOCAL PROTOTYPE, source411, session sess-20261214-0602-3kmy.
The closed sample is the first four rows of the first 186-row top branch.
The final conditional assembly helper explicitly retains the four other children.
No original HeavyMesh source, assignment order or endpoint is changed.
-/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

namespace E128FiniteLinksPrototype3kmy
open W160ConcreteFan W160RouterFinal W160MeshNodes

theorem links_cons_of_members {U K : Type*} [DecidableEq U] {n : ℕ}
    (archived : K → Fin n → U) {vs : List U} {rows : List (List U)}
    {k : K} {ks : List K}
    (head : ∀ u ∈ vs, u ∈ List.ofFn (archived k))
    (tail : links archived rows ks = true) :
    links archived (vs :: rows) (k :: ks) = true := by
  simpa [links] using And.intro head tail

theorem links_append {U K : Type*} [DecidableEq U] {n : ℕ}
    (archived : K → Fin n → U)
    {xs ys : List (List U)} {ks ls : List K}
    (hxs : links archived xs ks = true) (hys : links archived ys ls = true) :
    links archived (xs ++ ys) (ks ++ ls) = true := by
  induction xs generalizing ks with
  | nil =>
    cases ks with
    | nil => exact hys
    | cons _ _ => cases hxs
  | cons vs xs ih =>
    cases ks with
    | nil => cases hxs
    | cons k ks =>
      have hparts :
          vs.all (fun u => decide (u ∈ List.ofFn (archived k))) = true ∧
            links archived xs ks = true :=
        Bool.and_eq_true_iff.mp hxs
      exact Bool.and_eq_true_iff.mpr ⟨hparts.1, ih (ks := ks) hparts.2⟩

/-- Add one shared fan apex without re-deciding child membership predicates. -/
theorem links_map_cons {U K : Type*} [DecidableEq U] {n : ℕ}
    (archived : K → Fin n → U) (apex : U)
    {rows : List (List U)} {ks : List K}
    (h : links archived rows ks = true)
    (ha : ∀ k ∈ ks, apex ∈ List.ofFn (archived k)) :
    links archived (rows.map (fun vs => apex :: vs)) ks = true := by
  induction rows generalizing ks with
  | nil =>
    cases ks with
    | nil => rfl
    | cons k ks => simp [links] at h
  | cons vs rows ih =>
    cases ks with
    | nil => simp [links] at h
    | cons k ks =>
      have hh :
          (∀ u ∈ vs, u ∈ List.ofFn (archived k)) ∧
            links archived rows ks = true := by
        simpa [links] using h
      apply links_cons_of_members archived
      · intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · exact ha k (by simp)
        · exact hh.1 u hu
      · exact ih (ks := ks) hh.2 (fun j hj => ha j (List.mem_cons_of_mem k hj))

/-- Explicit columns certify membership with no search over the archived array. -/
theorem members_of_columns {U K : Type*} {n m : ℕ}
    (archived : K → Fin n → U) (k : K)
    (row : Fin m → U) (columns : Fin m → Fin n)
    (hcolumns : ∀ i, archived k (columns i) = row i) :
    ∀ u ∈ List.ofFn row, u ∈ List.ofFn (archived k) := by
  intro u hu
  obtain ⟨i, hi⟩ := List.mem_ofFn.mp hu
  exact List.mem_ofFn.mpr ⟨columns i, (hcolumns i).trans hi⟩
'''

TAIL = r'''

/-- Routing-only equality: no archive occurrence and only four output rows. -/
private theorem child858_rows :
    out858.map (fun vs => (29 : U) :: (0 : U) :: vs) =
      [List.ofFn row000, List.ofFn row001, List.ofFn row002, List.ofFn row003] := by
  rfl

/-- Closed four-row sample, awaiting actual Lean compilation and kernel replay. -/
theorem child858_linked :
    links archived (out858.map (fun vs => (29 : U) :: (0 : U) :: vs)) keys858 = true := by
  rw [child858_rows]
  exact links_cons_of_members archived row000_members
    (links_cons_of_members archived row001_members
      (links_cons_of_members archived row002_members
        (links_cons_of_members archived row003_members rfl)))

private theorem list_ofFn_five {α : Type*} (a0 a1 a2 a3 a4 : α) :
    List.ofFn (![a0, a1, a2, a3, a4] : Fin 5 → α) = [a0, a1, a2, a3, a4] := by
  change List.ofFn (Fin.cons a0 (Fin.cons a1 (Fin.cons a2
    (Fin.cons a3 (Fin.cons a4 (Fin.elim0 : Fin 0 → α)))))) = _
  simp only [List.ofFn_cons, List.ofFn_zero]

private theorem children878_list :
    List.ofFn children878 = [out858, out860, out862, out863, out865] := by
  exact list_ofFn_five out858 out860 out862 out863 out865

/-- Structural parent equality: routing data is normalized independently of archive lookup. -/
theorem out878_prefixed_children :
    out878.map (List.cons (29 : U)) =
      out858.map (fun vs => (29 : U) :: (0 : U) :: vs) ++
      out860.map (fun vs => (29 : U) :: (0 : U) :: vs) ++
      out862.map (fun vs => (29 : U) :: (0 : U) :: vs) ++
      out863.map (fun vs => (29 : U) :: (0 : U) :: vs) ++
      out865.map (fun vs => (29 : U) :: (0 : U) :: vs) := by
  have hout :
      out878 =
        out858.map (List.cons (0 : U)) ++ out860.map (List.cons (0 : U)) ++
        out862.map (List.cons (0 : U)) ++ out863.map (List.cons (0 : U)) ++
        out865.map (List.cons (0 : U)) := by
    unfold out878 output
    rw [children878_list]
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.map_append]
  rw [hout]
  simp only [List.map_append, List.map_map]

private theorem keys878_children :
    keys878 = keys858 ++ keys860 ++ keys862 ++ keys863 ++ keys865 := by
  rfl

/-- An assembly helper, not a closed first-branch certificate: 182 rows remain premises. -/
theorem branch878_from_remaining_children
    (h860 : links archived (out860.map (fun vs => (29 : U) :: (0 : U) :: vs)) keys860 = true)
    (h862 : links archived (out862.map (fun vs => (29 : U) :: (0 : U) :: vs)) keys862 = true)
    (h863 : links archived (out863.map (fun vs => (29 : U) :: (0 : U) :: vs)) keys863 = true)
    (h865 : links archived (out865.map (fun vs => (29 : U) :: (0 : U) :: vs)) keys865 = true) :
    links archived (out878.map (fun vs => (29 : U) :: vs)) keys878 = true := by
  rw [out878_prefixed_children, keys878_children]
  exact links_append archived child858_linked
    (links_append archived h860 (links_append archived h862 (links_append archived h863 h865)))

end E128FiniteLinksPrototype3kmy
'''


if __name__ == "__main__":
    main()
