"""Bounded static audit of original Group0 files; no Lean, proof, gate, or CI execution."""
from pathlib import Path
import hashlib
import importlib.util
import json
import re
import sys

P = Path(__file__).resolve().parent
SESSION = "sess-20261211-2255-82f0"
SOURCE = "b6e1c930043bbd5dbd883a7db46735e5ce6b2135"
HELPER_SHA = "8288fada3b67077cfc93dac8274e7430260b244a968234ad53ab13a4294d545e"
ROOT_PATH = P.parent / "proofscope-e107-82f0/lemmas/E107Session82f0/Prototype/Root.lean"


def fp(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}


def load(name):
    return json.loads((P / name).read_bytes())


def put(name, value):
    (P / name).write_bytes((json.dumps(value, indent=2, ensure_ascii=False) + "\n").encode())


def reducer_review(row, helper):
    raw = (P / "originals" / (row["id"] + ".lean")).read_bytes()
    assert fp(raw) == {k: row[k] for k in ("bytes", "sha256", "git_blob")}
    text = raw.decode()
    code = helper.without_comments(text)
    assert re.findall(r"^import (\S+)\s*$", code, re.M) == row["imports"]
    assert raw.count(b"/-!") == 0
    assert re.findall(r"\b(?:sorry|admit|axiom|native_decide)\b", code) == []
    hypotheses = [(n, int(a), int(b)) for n, a, b in re.findall(
        r"^def (H\d+) : Prop := ∀ i : Nat, (\d+) ≤ i → i < (\d+) → RawRefuted i$", code, re.M)]
    expected = [("H1", 0, 101), ("H2", 101, 133), ("H3", 133, 163)] if row["id"] == "reduction01" else [("H1", 0, 163), ("H2", 163, 256)]
    assert hypotheses == expected
    declaration = "theorem main : " + " → ".join(n for n, _, _ in hypotheses) + " → " + row["target"] + " := by"
    assert declaration in code
    start = text.index(declaration)
    body = text[start:text.index("\nend ", start)].rstrip()
    if row["id"] == "reduction01":
        assert "by_cases bound1 : i < 101" in body and "by_cases bound2 : i < 133" in body
        assert "exact h1 i (by omega) bound1" in body
        assert "exact h2 i (by omega) bound2" in body
        assert "exact h3 i (by omega) hhi" in body
    else:
        assert "by_cases bound1 : i < 163" in body
        assert ".refuted_iff_raw i packedCopy validWordsCopy (by rfl) (by rfl)).mpr" in body
        assert "exact h1 i (by omega) bound1" in body and "exact h2 i (by omega) hhi" in body
    first = raw.index(b"/-")
    end = raw.index(b"-/", first) + 2
    modeled = raw[:first + 2] + b"!" + raw[first + 2:]
    assert modeled.replace(b"/-!", b"/-", 1) == raw
    return {"source_row": row, "actual": fp(raw), "imports_verified": True,
            "hypotheses": hypotheses, "original_declaration_and_body": body,
            "credit_header": raw[first:end].decode(), "module_docstring_count": 0,
            "hypothetical_docs_only_change": {"inserted_byte": "!", "byte_offset": first + 2,
                "modeled": fp(modeled), "inverse_exact": True, "proof_copy_written": False}}


def main():
    binding = load("source-bindings.json")
    assert binding["source_commit"] == SOURCE
    assert binding["full_source_manifest"]["sha256"] == "d7aa54f2ded720e4b9a18b2f5042006c090507c97bbfa52a674ae83ff45aa1b6"
    rows = {r["id"]: r for r in binding["files"]}
    fetched = load("retrieval.json")
    assert {r["id"] for r in fetched} == {"reduction01", "leaf00", "leaf01", "leaf02"}
    for record in fetched:
        row = rows[record["id"]]
        assert record["ref"] == SOURCE and record["path"] == row["source_path"]
        assert record["git_blob"] == row["git_blob"]
    helper_raw = (P / "leaf-review.reference.py").read_bytes()
    assert fp(helper_raw)["sha256"] == HELPER_SHA
    sys.dont_write_bytecode = True
    spec = importlib.util.spec_from_file_location("frozen_leaf_review", P / "leaf-review.reference.py")
    helper = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(helper)
    helper.P = P
    prior = {r["index"]: r for r in load("prior-cases.reference.json")["cases"]}
    assert set(prior) == set(range(163))
    root_ns = rows["root"]["module"].replace("OMAReductions.", "OMA.", 1)
    leaf_ids = ("leaf00", "leaf01", "leaf02")
    leaves = [helper.inspect_leaf(rows[name], root_ns, prior) for name in leaf_ids]
    assert [r["case_range_half_open"] for r in leaves] == [[0, 101], [101, 133], [133, 163]]
    coverage = [r["index"] for leaf in leaves for r in leaf["cases"]]
    assert coverage == list(range(163))
    mid = reducer_review(rows["reduction01"], helper)
    quad = reducer_review(rows["reduction00"], helper)
    mid_ns = rows["reduction01"]["module"].replace("OMAReductions.", "OMA.", 1)
    quad_ns = rows["reduction00"]["module"].replace("OMAReductions.", "OMA.", 1)
    for index, name in enumerate(leaf_ids, 1):
        assert rows[name]["target"] == mid_ns + ".H" + str(index)
        assert rows[name]["imports"] == [rows["reduction01"]["module"]]
    assert rows["reduction01"]["target"] == quad_ns + ".H1"
    assert rows["reduction01"]["imports"] == [rows["reduction00"]["module"]]
    assert rows["reduction00"]["target"] == root_ns + ".H1"
    assert rows["reduction00"]["imports"] == [rows["root"]["module"]]
    group163 = load("group163.reference.json")
    assert group163["source"]["sha256"] == "a62e0f010ac1d48131300a01e906b66476f6b94b0c20c93af2db5dfd9f6d5101"
    assert group163["source_commit"] == SOURCE
    assert group163["exact_composition"]["target"] == quad_ns + ".H2"
    assert group163["exact_composition"]["range"] == [163, 256]
    assert group163["exact_composition"]["cases"] == list(range(163, 256))
    assert group163["exact_composition"]["reducer"] == rows["reduction02"]["theorem"]
    assert not group163["group_closed"] and not group163["new_lemma_acceptance"]
    accepted_raw = (P / "accepted-case255-audit.reference.json").read_bytes()
    assert fp(accepted_raw)["sha256"] == "d4fdb6669f15469693d07bec5094b5a2a02019ab4151c25926dd55a9637a0f0a"
    accepted = json.loads(accepted_raw)
    assert accepted["complete"] and accepted["external_artifact_authenticated"] and accepted["failure"] is None
    assert accepted["stock_sequence_accepted"] and accepted["strict_native_sequence_accepted"]
    assert accepted["run_id"] == 48941261611 and accepted["head_sha"] == "e18f03d7f0dd441784fff76e864e0a0c4126fc1f"
    assert accepted["stock_stages"] == 4 and accepted["strict_compiler_passes"] == accepted["independent_kernel_passes"] == 5
    assert accepted["exact_type_checks"] == 4 and len(accepted["public_axiom_reports"]) == 8
    assert all(set(a["axioms"]) <= {"propext", "Classical.choice", "Quot.sound"} for a in accepted["public_axiom_reports"])
    assert quad["hypothetical_docs_only_change"]["modeled"]["sha256"] == accepted["source_sha256"]["quadrant"]
    root_raw = ROOT_PATH.read_bytes()
    assert fp(root_raw)["sha256"] == accepted["source_sha256"]["root"]
    assert root_raw.count(b"/-!") == 1
    assert fp(root_raw.replace(b"/-!", b"/-", 1)) == {k: rows["root"][k] for k in ("bytes", "sha256", "git_blob")}
    root_h1 = re.findall(r"^def H1 : Prop := .*$", root_raw.decode(), re.M)
    assert root_h1 == ["def H1 : Prop := ∀ i : Nat, i < 256 → E107Copy91.Refuted i"]
    totals = {k: sum(leaf["totals"][k] for leaf in leaves) for k in leaves[0]["totals"]}
    assert totals["cases"] == totals["trace_start"] == totals["trace_finalize"] == 163
    assert totals["decide_kernel_goals"] == totals["trace_extend"] + totals["trace_finalize"]
    old_totals = group163["group_inventory"]
    combined = {k: totals[k] + old_totals[k] for k in totals}
    assert combined["cases"] == combined["trace_start"] == combined["trace_finalize"] == 256
    report = {
        "schema": "e107-group0-read-only-preflight-v1", "session_id": SESSION,
        "status": "STATIC_ORIGINAL_SOURCE_AUDIT_NO_NEW_CLAIM", "source_commit": SOURCE,
        "scope": "Original reduction01 and original leaves00/01/02 for [0,163), with the exact accepted quadrant00.main join to root.H1.",
        "source_bindings": {"path": "source-bindings.json", **fp((P / "source-bindings.json").read_bytes())},
        "reviewer_boundary": {"unchanged_generic_reader": {"path": "leaf-review.reference.py", **fp(helper_raw)},
            "generic_reader_used_for": list(leaf_ids), "all_original_sources_read_in_full": True},
        "leaves_read_in_full": leaves, "reducer01": mid, "accepted_quadrant00": quad,
        "group_inventory": totals, "exact_once_indices": coverage,
        "exact_composition": {
            "R_alias_for_explanation_only": mid_ns, "Q_alias_for_explanation_only": quad_ns,
            "root_namespace": root_ns,
            "group_application": rows["reduction01"]["theorem"] + " p00 p01 p02 : " + rows["reduction01"]["target"],
            "group_premises": [{"placeholder": "p" + name[-2:], "source": name, "exact_type": rows[name]["target"]} for name in leaf_ids],
            "group_range": [0, 163],
            "quadrant_application": rows["reduction00"]["theorem"] + " (" + rows["reduction01"]["theorem"] + " p00 p01 p02) p163 : " + rows["reduction00"]["target"],
            "quadrant_group163_premise": {"placeholder": "p163", "exact_type": quad_ns + ".H2", "range": [163, 256],
                "static_reference": group163["source"], "group_closed_at_this_review": False},
            "quadrant_range": [0, 256], "root_H1_literal_definition": root_h1[0],
            "root_other_three_quadrant_obligations_remain": [[256, 512], [512, 768], [768, 990]],
            "equations_are_source_design_only_not_generated_or_checked_declarations": True,
            "all_original_leaf_exports_collide_at_global_OMA_solution": True,
            "fresh_unique_exports_and_combined_strict_kernel_type_axiom_checks_required": True},
        "combined_quadrant_static_inventory_including_prior_Group163": combined,
        "accepted_reused_dependency": {"run_id": accepted["run_id"], "activation": accepted["head_sha"],
            "audit_reference": {"path": "accepted-case255-audit.reference.json", **fp(accepted_raw)},
            "root_read_only": {"path": str(ROOT_PATH), **fp(root_raw)},
            "quadrant_modeled_docs_only_copy_matches_actual_accepted_source": True,
            "accepted_original_reducer_signature_remains_conditional_on_both_quadrant_premises": True,
            "does_not_accept_leaves00_01_02_or_either_new_group_closure": True},
        "size": {"four_fresh_original_sources_bytes": sum(rows[x]["bytes"] for x in ("reduction01", *leaf_ids)),
            "max_original_source_bytes": max(rows[x]["bytes"] for x in ("reduction01", *leaf_ids)),
            "stock_per_file_cap": 524288,
            "hypothetical_docs_only_headroom": {x: 524288 - rows[x]["bytes"] - 1 for x in ("reduction01", *leaf_ids)}},
        "limits": [
            "This verifies original source hashes, imports, public types, interval splits, literal trace dependencies/offsets/counts and exact source composition only.",
            "No finite equality, trace refutation, namespace wrapper, composition, Lean theorem, or compiled object was executed or accepted.",
            "No runtime or memory prediction follows from source size or computational goal counts.",
            "Original credits and all proof/data bytes are preserved. The axiom word in attribution prose is not an axiom declaration.",
            "Fresh narrow ownership and source/gate reviews are required before any proof copies, gate, or CI; Group163 work takes priority when assigned."
        ],
        "new_proof_files": False, "new_gate": False, "new_claim": False, "new_ci": False,
        "lean_execution": False, "new_lemma_acceptance": False, "group_closed": False,
        "quadrant_closed": False, "full_990_proved": False, "frozen_gate_changes": False,
    }
    assert (P / "leaf-review.reference.py").read_bytes() == helper_raw
    put("preflight-report.json", report)
    files = [{"path": str(f.relative_to(P)), **fp(f.read_bytes())} for f in sorted(P.rglob("*"))
             if f.is_file() and f.name != "staging-manifest.json" and "__pycache__" not in f.parts]
    manifest = {"session_id": SESSION, "status": report["status"], "files": files,
                "file_count": len(files), "total_bytes": sum(f["bytes"] for f in files),
                "new_proof_or_gate_or_claim_or_ci": False}
    assert manifest["total_bytes"] < 2_000_000
    put("staging-manifest.json", manifest)
    print(json.dumps({"status": report["status"], "group_inventory": totals,
                      "leaves": [{"id": x["id"], "totals": x["totals"]} for x in leaves],
                      "combined_quadrant_inventory": combined,
                      "report": fp((P / "preflight-report.json").read_bytes()),
                      "manifest": fp((P / "staging-manifest.json").read_bytes()),
                      "files": len(files), "bytes": manifest["total_bytes"]}, indent=2))


if __name__ == "__main__":
    main()
