#!/usr/bin/env python3
"""Build an uncompiled, inactive HeavyMesh proof decomposition from pinned bytes.

This program never executes Lean or changes repository files or Git references.
The finite-data report is a sanity check, not a proof of any Lean declaration.
"""
from __future__ import annotations
import difflib
import hashlib
import importlib.util
import json
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parent
WORK = ROOT.parent
REPO = WORK / "math-work"
COMMIT = "a566d2f8ce0a2c83cfb3bdc16dc7d767861f9971"
TREE = "152d47f6394e2304697e8acb77f9ac50963857bf"
MANIFEST = "verification/erdos128/session-3kmy/geometry/source-manifest.json"
TARGET = "lemmas/E128Session3kmy/Geometry/HeavyMesh.lean"
REPORT_SHA256 = "4f807cd3227578b3567b70270fe9e2fadf1e3c01369481e7239c3e213cbf6307"


def binding(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}


def git(*args):
    return subprocess.run(["git", "--no-replace-objects", *args], cwd=REPO,
                          check=True, capture_output=True, timeout=60).stdout


def save_json(path, value):
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")


def append_expression(names):
    return " ++\n      ".join(names)


assert git("rev-parse", COMMIT + "^{tree}").decode().strip() == TREE
manifest_bytes = git("show", COMMIT + ":" + MANIFEST)
manifest = json.loads(manifest_bytes)
sources = {}
for row in manifest["modules"] + [manifest["contract"]]:
    raw = git("show", COMMIT + ":" + row["path"])
    assert all(binding(raw)[key] == row[key] for key in binding(raw)), row["module"]
    sources[row["module"]] = raw.decode()
assert len(sources) == 58
original = sources["HeavyMesh"]
report_bytes = (WORK / "routing-data-draft/routing-data-report.json").read_bytes()
assert hashlib.sha256(report_bytes).hexdigest() == REPORT_SHA256
report = json.loads(report_bytes)
assert report["source_commit"] == COMMIT and report["source_tree"] == TREE
assert report["status"] == "PYTHON_FINITE_DATA_CHECK_PASSED_NOT_LEAN_PROOF"
assert report["membership_obligations_checked"] == 10060 and report["membership_failures"] == 0
nodes = {row["node"]: row for row in report["node_counts"]}
assert nodes["out884"]["children"] == ["out878", "out879", "out880", "out881", "out882", "out883"]
assert nodes["out883"]["children"] == ["out864", "out866", "out869", "out875", "out876", "out877"]
assert "def children883 : Fin 6 → List (List U) := ![out864,out866,out869,out875,out876,out877]" in sources["FaceLayer8Part00"]
assert "def out883 : List (List U) := output (30 : U) children883" in sources["FaceLayer8Part00"]
assert "def children884 : Fin 6 → List (List U) := ![out878,out879,out880,out881,out882,out883]" in sources["FaceLayer9Part00"]
assert "def out884 : List (List U) := output (29 : U) children884" in sources["FaceLayer9Part00"]

spec = importlib.util.spec_from_file_location("pinned_routing_literal_parser",
                                            WORK / "routing-data-draft/check_routing_data.py")
parser_module = importlib.util.module_from_spec(spec)
spec.loader.exec_module(parser_module)
assignment_line = parser_module.unique_line(original, "assignments")
assert assignment_line.startswith("def assignments : List (Fin 1006) := #[")
assert assignment_line.endswith("].toList")
assignments = parser_module.literal(assignment_line.split(":=", 1)[1][:-len(".toList")], "#[")
assert sorted(assignments) == list(range(1006))

chunk_nodes = ["out878", "out879", "out880", "out881", "out882",
               "out864", "out866", "out869", "out875", "out876", "out877"]
sizes = [nodes[node]["rows"] for node in chunk_nodes]
assert sizes == [186, 174, 177, 12, 12, 80, 121, 69, 9, 5, 161]
assert sum(sizes) == 1006 and max(sizes) == 186
chunks, offset = [], 0
for i, (node, count) in enumerate(zip(chunk_nodes, sizes)):
    chunks.append({"index": i, "node": node, "row_count": count,
                   "row_start_inclusive": offset, "row_end_exclusive": offset + count,
                   "prefix_vertices": [29] if i < 5 else [29, 30],
                   "keys": assignments[offset:offset + count]})
    offset += count
assert [key for chunk in chunks for key in chunk["keys"]] == assignments

append_lemma = '''namespace W160RouterFinal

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

end W160RouterFinal

'''

structural_lemmas = '''private theorem list_ofFn_six_3kmy {α : Type*} (a0 a1 a2 a3 a4 a5 : α) :
    List.ofFn (![a0, a1, a2, a3, a4, a5] : Fin 6 → α) = [a0, a1, a2, a3, a4, a5] := by
  change List.ofFn (Fin.cons a0 (Fin.cons a1 (Fin.cons a2
    (Fin.cons a3 (Fin.cons a4 (Fin.cons a5 (Fin.elim0 : Fin 0 → α))))))) = _
  simp only [List.ofFn_cons, List.ofFn_zero]

private theorem children884_list_3kmy :
    List.ofFn children884 = [out878, out879, out880, out881, out882, out883] := by
  exact list_ofFn_six_3kmy out878 out879 out880 out881 out882 out883

private theorem children883_list_3kmy :
    List.ofFn children883 = [out864, out866, out869, out875, out876, out877] := by
  exact list_ofFn_six_3kmy out864 out866 out869 out875 out876 out877

'''

row_names, key_names, proof_names = [], [], []
pieces = [structural_lemmas]
for chunk in chunks:
    i = chunk["index"]
    row_name, key_name, proof_name = (f"linkedRows{i:02d}_3kmy", f"linkedKeys{i:02d}_3kmy",
                                      f"linkedChunk{i:02d}_3kmy")
    row_names.append(row_name); key_names.append(key_name); proof_names.append(proof_name)
    prefix = " :: ".join(f"({v} : U)" for v in chunk["prefix_vertices"])
    pieces.append(f"private def {row_name} : List (List U) :=\n  {chunk['node']}.map (fun vs => {prefix} :: vs)\n")
    numbers = ",".join(map(str, chunk["keys"]))
    pieces.append(f"private def {key_name} : List (Fin 1006) :=\n  #[{numbers}].toList\n")
    pieces.append(f"private theorem {proof_name} :\n    W160RouterFinal.links archived {row_name} {key_name} = true := by\n  decide +kernel\n\n#print axioms {proof_name}\n\n")

pieces.append("private theorem assignments_chunks_3kmy :\n    assignments =\n      " + append_expression(key_names) + " := by\n  rfl\n\n")
pieces.append("private theorem out884_chunks_3kmy :\n    out884 =\n      " + append_expression(row_names) + ''' := by
  have htop :
      out884 =
        out878.map (List.cons (29 : U)) ++ out879.map (List.cons (29 : U)) ++
        out880.map (List.cons (29 : U)) ++ out881.map (List.cons (29 : U)) ++
        out882.map (List.cons (29 : U)) ++ out883.map (List.cons (29 : U)) := by
    unfold out884 output
    rw [children884_list_3kmy]
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.map_append]
  have hlast :
      out883 =
        out864.map (List.cons (30 : U)) ++ out866.map (List.cons (30 : U)) ++
        out869.map (List.cons (30 : U)) ++ out875.map (List.cons (30 : U)) ++
        out876.map (List.cons (30 : U)) ++ out877.map (List.cons (30 : U)) := by
    unfold out883 output
    rw [children883_list_3kmy]
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.map_append]
''')
pieces.append("  unfold " + " ".join(row_names) + "\n  rw [htop, hlast]\n  simp only [List.map_append, List.map_map]\n\n")

original_linked = "theorem linked : W160RouterFinal.links archived out884 assignments = true := by decide +kernel"
assert original.count(original_linked) == 1
assembly = proof_names[-1]
for name in reversed(proof_names[:-1]):
    assembly = f"(W160RouterFinal.links_append archived {name}\n    {assembly})"
new_linked = "theorem linked : W160RouterFinal.links archived out884 assignments = true := by\n" \
             "  rw [out884_chunks_3kmy, assignments_chunks_3kmy]\n  exact " + assembly + "\n"
draft = original.replace("namespace W160ConcreteFan\n", append_lemma + "namespace W160ConcreteFan\n", 1)
draft = draft.replace(original_linked, "".join(pieces) + new_linked)
assert parser_module.unique_line(draft, "assignments") == assignment_line
assert draft[draft.index("theorem heavy_mesh "):] == original[original.index("theorem heavy_mesh "):]
assert draft[draft.index("def topDen "):draft.index("private theorem list_ofFn_six_3kmy")] == \
       original[original.index("def topDen "):original.index(original_linked)]
assert "theorem linked : W160RouterFinal.links archived out884 assignments = true := by\n" in draft
assert not re.search(r"\b(?:sorry|admit|axiom|native_decide|unsafe)\b", draft)
draft = draft.replace(assignment_line, "#print axioms topSpan\n\n" + assignment_line, 1)
progress_markers = ["#print axioms topSpan"] + ["#print axioms " + name for name in proof_names]
assert all(draft.count(marker + "\n") == 1 for marker in progress_markers)
without_progress_markers = draft
for marker in progress_markers:
    without_progress_markers = without_progress_markers.replace(marker + "\n\n", "", 1)
assert without_progress_markers[without_progress_markers.index("def topDen "):without_progress_markers.index("private theorem list_ofFn_six_3kmy")] == \
       original[original.index("def topDen "):original.index(original_linked)]
assert draft[draft.index("theorem heavy_mesh "):] == original[original.index("theorem heavy_mesh "):]

draft_bytes = draft.encode()
(ROOT / "HeavyMesh.lean").write_bytes(draft_bytes)
(ROOT / "HeavyMesh.patch").write_text("".join(difflib.unified_diff(original.splitlines(True), draft.splitlines(True),
    fromfile="a/" + TARGET, tofile="b/" + TARGET)))
candidate = json.loads(manifest_bytes)
target_entry = next(row for row in candidate["modules"] if row["module"] == "HeavyMesh")
target_entry.update(binding(draft_bytes))
save_json(ROOT / "source-manifest-candidate.json", candidate)
changed = [row["module"] for row, before in zip(candidate["modules"], manifest["modules"]) if row != before]
assert changed == ["HeavyMesh"]
assert {k: v for k, v in candidate.items() if k != "modules"} == {k: v for k, v in manifest.items() if k != "modules"}

summary = {
    "schema_version": 1, "kind": "UNCOMPILED_HEAVY_MESH_LINKS_DECOMPOSITION_CANDIDATE",
    "session_id": "sess-20261214-0602-3kmy", "status": "LOCAL_UNCOMPILED_NOT_ACTIVATED",
    "base_commit": COMMIT, "base_tree": TREE, "target_path": TARGET,
    "original_source": binding(original.encode()), "candidate_source": binding(draft_bytes),
    "original_geometry_manifest": binding(manifest_bytes),
    "candidate_geometry_manifest": binding((ROOT / "source-manifest-candidate.json").read_bytes()),
    "sanity_report": binding(report_bytes), "authenticated_base_sources": len(sources),
    "chunk_count": len(chunks), "row_count": sum(sizes), "maximum_chunk_rows": max(sizes),
    "membership_obligations": 10060,
    "progress_markers": progress_markers,
    "progress_marker_interpretation": "Informational #print axioms commands occur after topSpan and each of the eleven chunk proofs. "
                                      "They change no theorem type or proof body and do not replace either required named-axiom audit.",
    "prefix_boundaries": [0] + [chunk["row_end_exclusive"] for chunk in chunks],
    "chunks": [{k: v for k, v in chunk.items() if k != "keys"} | {
        "assignment_slice_sha256": hashlib.sha256(json.dumps(chunk["keys"], separators=(",", ":")).encode()).hexdigest()
    } for chunk in chunks],
    "preserved": ["exact assignments declaration", "exact linked theorem type",
                  "all original topDen/topNum/topSpan source", "entire original heavy_mesh block",
                  "archived and all generated graph sources", "imports and resource options",
                  "57 geometry modules plus independent contract", "full source module count 2248"],
    "approach": "An inductive Boolean links_append lemma joins eleven independently kernel-decided chunks. "
                "Symbolic six-child List.ofFn/flatten/map identities establish the exact output concatenation; "
                "the original assignment list is identified with copied literal slices by reflexivity.",
    "lean_execution": False, "kernel_acceptance": None, "source_files_in_repository_modified": False,
    "git_refs_modified": False, "production_controls_modified": False,
    "obstacles": [
        "The draft has not been elaborated or kernel-checked; strict compilation may reveal local tactic/elaboration details.",
        "The resource profile of each decide +kernel chunk and the complete resulting object is unknown until the hosted bounded test.",
        "assignments_chunks_3kmy uses definitional equality on 1006 labels; no numeric/graph identity is assumed as an axiom.",
        "The current diagnostic source guard must explicitly pin the new HeavyMesh bytes/source commit while retaining all54 inherited-object/source bindings and the exact original registered type.",
        "The source manifest candidate changes only the HeavyMesh byte binding and remains uncommitted; root must freeze it against the actual source commit before execution."
    ],
    "interpretation": "A proposed Lean proof decomposition prompted by an actual compile RSS-gate failure, not an accepted proof. "
                      "The prior address-space import error establishes no source failure. The finite-data report is not a Lean proof."
}
save_json(ROOT / "draft-review.json", summary)
print(json.dumps({"status": summary["status"], "source": summary["candidate_source"],
                  "chunk_sizes": sizes, "boundaries": summary["prefix_boundaries"],
                  "manifest": summary["candidate_geometry_manifest"]}, sort_keys=True))
