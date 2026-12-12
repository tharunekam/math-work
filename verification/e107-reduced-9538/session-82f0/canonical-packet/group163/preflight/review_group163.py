"""Read-only continuation audit of existing original files, not a proof or CI run."""
from pathlib import Path
import hashlib
import importlib.util
import json
import re
import sys

P = Path(__file__).resolve().parent
SESSION = "sess-20261211-2255-82f0"
FROZEN_HELPER_SHA = "8288fada3b67077cfc93dac8274e7430260b244a968234ad53ab13a4294d545e"


def fp(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}


def inspect_singleton(row, root_ns, prior, accepted, helper):
    """Audit the actual subst-style singleton without changing the frozen disjunction reader."""
    raw = (P / "originals/leaf05.lean").read_bytes()
    assert fp(raw) == {k: row[k] for k in ("bytes", "sha256", "git_blob")}
    text = raw.decode()
    code = helper.without_comments(text)
    assert row["range"] == [255, 256]
    assert re.findall(r"^import (\S+)\s*$", code, re.M) == row["imports"]
    assert re.findall(r"^theorem ([^\s:]+) : ([^\n]+) := by$", code, re.M) == [("OMA.solution", row["target"])]
    assert text.count("/-!") == 0
    assert "have eq : i = 255 := by omega\n  subst i\n" in code
    assert "have alternatives" not in code and "rcases alternatives" not in code
    assert code.count(root_ns + ".refuted_iff_raw 255 _ _ (by rfl) (by rfl)).mp") == 1
    assert code.count(root_ns + ".trace_start 255 table255") == 1
    assert code.count("have t1 := " + root_ns + ".trace_extend 255 9552 table255 block255_0 t0 (by decide +kernel)") == 1
    assert code.count("exact " + root_ns + ".trace_finalize 255 9560 table255 t1 (by decide +kernel)") == 1
    assert code.count("(by decide +kernel)") == 2
    assert code.count(".trace_extend ") == code.count(".trace_finalize ") == 1
    blocks = re.findall(r"private def block255_(\d+)\s*:\s*List Nat\s*:=\s*\[(.*?)\]", code, re.S)
    assert len(blocks) == 1 and blocks[0][0] == "0"
    tokens = [t.strip() for t in blocks[0][1].split(",") if t.strip()]
    assert len(tokens) == 9 and all(re.fullmatch(r"0x[0-9a-fA-F]+|\d+", t) for t in tokens)
    words = [helper.natural(t) for t in tokens]
    table = code[code.index("private def table255"):code.index("private def block255_0")]
    pairs = re.findall(r"if j = (\d+) then \((0x[0-9a-fA-F]+|\d+), (0x[0-9a-fA-F]+|\d+)\)", table)
    assert len(pairs) == 1 and pairs[0][0] == "0"
    assert {k: prior[255][k] for k in ("blocks", "words", "final_id", "chunks")} == {
        "blocks": 1, "words": 9, "final_id": 9560, "chunks": 1}
    assert 9552 + len(words) - 1 == 9560
    forbidden = re.findall(r"\b(?:sorry|admit|axiom|native_decide)\b", code)
    assert forbidden == []
    assert re.findall(r"^(?:def|abbrev|theorem)\s+(\S+)", code, re.M) == ["OMA.solution"]
    start = raw.index(b"/-"); end = raw.index(b"-/", start) + 2
    modeled = raw[:start + 2] + b"!" + raw[start + 2:]
    assert modeled.replace(b"/-!", b"/-", 1) == raw
    assert fp(modeled)["sha256"] == accepted["source_sha256"]["leaf"] == "4f1b2a558bcef73bea8f8cc6dfc2b4d72c3d5dcecbfeb0152f7c831674df879f"
    record = {"index": 255, "trace_extend_calls": 1, "trace_finalize_calls": 1,
        "words": 9, "table_chunks": 1, "first_trace_id": 9552, "final_empty_id": 9560,
        "decide_kernel_goals": 2, "block_word_counts": [9],
        "max_instruction_word_bits": max(v.bit_length() for v in words),
        "max_packed_table_integer_bits": max(helper.natural(t).bit_length() for t in pairs[0][1:]),
        "source_call_dependencies_offsets_and_case_names_exact": True}
    return {"id": "leaf05", "source_row": row, "actual_original": fp(raw),
        "local_original": "originals/leaf05.lean", "imports_verified": True,
        "public_theorem": "OMA.solution", "public_type": row["target"],
        "explicit_reduction_premises": 0, "case_range_half_open": [255, 256],
        "case_split_text": "have eq : i = 255 := by omega; subst i",
        "credit_header": raw[start:end].decode(), "module_docstring_count": 0,
        "hypothetical_docs_only_change": {"inserted_byte": "!", "byte_offset": start + 2,
            "modeled": fp(modeled), "inverse_exact": True, "proof_copy_written": False},
        "comment_aware_forbidden_tokens": forbidden,
        "preserved_attribution_contains_non_declaration_axiom_word": "axiom" in raw[start:end].decode(),
        "cases": [record], "totals": {"cases": 1, "trace_start": 1, "trace_extend": 1,
            "trace_finalize": 1, "decide_kernel_goals": 2, "words": 9, "table_chunks": 1},
        "source_statics_only": True, "any_computational_equality_executed": False,
        "separate_singleton_reader": True,
        "previously_accepted_docs_only_copy": {"run_id": accepted["run_id"], "head_sha": accepted["head_sha"],
            "source_sha256": accepted["source_sha256"]["leaf"], "exact_modeled_doc_copy_hash_match": True,
            "new_acceptance_claimed": False}}


def main():
    bindings = json.loads((P / "source-bindings.json").read_bytes())
    accepted_raw = (P / "accepted-case255-audit.reference.json").read_bytes()
    assert fp(accepted_raw)["sha256"] == "d4fdb6669f15469693d07bec5094b5a2a02019ab4151c25926dd55a9637a0f0a"
    accepted = json.loads(accepted_raw)
    assert accepted["complete"] and accepted["external_artifact_authenticated"] and accepted["failure"] is None
    assert accepted["stock_sequence_accepted"] and accepted["strict_native_sequence_accepted"]
    assert accepted["run_id"] == 48941261611 and accepted["head_sha"] == "e18f03d7f0dd441784fff76e864e0a0c4126fc1f"
    assert accepted["stock_stages"] == 4 and accepted["strict_compiler_passes"] == accepted["independent_kernel_passes"] == 5
    assert accepted["exact_type_checks"] == 4 and len(accepted["public_axiom_reports"]) == 8
    assert all(set(a["axioms"]) <= {"propext", "Classical.choice", "Quot.sound"} for a in accepted["public_axiom_reports"])
    rows = {x["id"]: x for x in bindings["files"]}
    helper_raw = (P / "leaf-review.reference.py").read_bytes()
    assert fp(helper_raw)["sha256"] == FROZEN_HELPER_SHA
    sys.dont_write_bytecode = True
    spec = importlib.util.spec_from_file_location("frozen_leaf_review", P / "leaf-review.reference.py")
    helper = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(helper)
    helper.P = P
    prior = {x["index"]: x for x in json.loads((P / "prior-cases.reference.json").read_bytes())["cases"]}
    root_ns = rows["reduction00"]["imports"][0].replace("OMAReductions.", "OMA.", 1)
    leaves = [helper.inspect_leaf(rows[x], root_ns, prior) for x in ("leaf03", "leaf04")]
    leaves.append(inspect_singleton(rows["leaf05"], root_ns, prior, accepted, helper))
    mid = rows["reduction02"]
    quad = rows["reduction00"]
    accepted_dependency_bindings = []
    for x, accepted_role in ((mid, "intermediate"), (quad, "quadrant")):
        raw = (P / "originals" / (x["id"] + ".lean")).read_bytes()
        assert fp(raw) == {k: x[k] for k in ("bytes", "sha256", "git_blob")}
        assert raw.count(b"/-!") == 0
        start = raw.index(b"/-")
        modeled = raw[:start + 2] + b"!" + raw[start + 2:]
        assert modeled.replace(b"/-!", b"/-", 1) == raw
        assert fp(modeled)["sha256"] == accepted["source_sha256"][accepted_role]
        accepted_dependency_bindings.append({"id": x["id"], "accepted_role": accepted_role,
            "original": fp(raw), "modeled_docs_only_copy": fp(modeled),
            "exact_accepted_source_hash_match": True, "proof_copy_written": False})
    text = (P / "originals/reduction02.lean").read_bytes().decode()
    declaration = "theorem main : H1 → H2 → H3 → " + mid["target"] + " := by"
    assert declaration in text
    hypotheses = [(n, int(a), int(b)) for n, a, b in re.findall(
        r"^def (H\d+) : Prop := ∀ i : Nat, (\d+) ≤ i → i < (\d+) → RawRefuted i$", text, re.M)]
    assert hypotheses == [("H1", 163, 222), ("H2", 222, 255), ("H3", 255, 256)]
    assert "by_cases bound1 : i < 222" in text and "by_cases bound2 : i < 255" in text
    quad_text = (P / "originals/reduction00.lean").read_bytes().decode()
    quad_hypotheses = [(n, int(a), int(b)) for n, a, b in re.findall(
        r"^def (H\d+) : Prop := ∀ i : Nat, (\d+) ≤ i → i < (\d+) → RawRefuted i$", quad_text, re.M)]
    assert quad_hypotheses == [("H1", 0, 163), ("H2", 163, 256)]
    assert "theorem main : H1 → H2 → " + quad["target"] + " := by" in quad_text
    ns = mid["module"].replace("OMAReductions.", "OMA.", 1)
    for idx, key in enumerate(("leaf03", "leaf04", "leaf05"), 1):
        assert rows[key]["target"] == ns + ".H" + str(idx)
        assert rows[key]["imports"] == [mid["module"]]
    coverage = [i for x in leaves for i in range(*x["case_range_half_open"])]
    assert coverage == list(range(163, 256))
    totals = {k: sum(x["totals"][k] for x in leaves) for k in leaves[0]["totals"]}
    assert totals["cases"] == totals["trace_finalize"] == 93
    assert totals["trace_extend"] == 180 and totals["decide_kernel_goals"] == 273
    assert totals["words"] == 3900 and totals["table_chunks"] == 127
    start = text.index(declaration)
    body = text[start:text.index("\nend ", start)].rstrip()
    report = {
        "schema": "e107-group163-read-only-preflight-v1", "session_id": SESSION,
        "status": "STATIC_ORIGINAL_SOURCE_AUDIT_NO_NEW_CLAIM",
        "source_commit": bindings["source_commit"], "leaves_read_in_full": leaves,
        "reviewer_boundary": {"unchanged_generic_reader": {"path": "leaf-review.reference.py", **fp(helper_raw)},
            "generic_reader_used_only_for": ["leaf03", "leaf04"],
            "singleton05_audited_separately_without_rewriting_its_source": True},
        "group_inventory": totals,
        "exact_composition": {"reducer": mid["theorem"], "target": mid["target"],
            "original_hypotheses": hypotheses, "original_declaration_and_body": body,
            "equation": mid["theorem"] + " (p03 : " + rows["leaf03"]["target"] + ") (p04 : " + rows["leaf04"]["target"] + ") (p05 : " + rows["leaf05"]["target"] + ") : " + mid["target"],
            "range": [163, 256], "cases": coverage,
            "remaining_quadrant_premise": [0, 163],
            "original_quadrant_hypotheses": quad_hypotheses,
            "original_global_OMA_solution_collision": True,
            "requires_freshly_checked_unique_exports_and_composition": True},
        "accepted_reused_dependency": {"scope": "Exact Case255 root/quadrant/intermediate plus leaf05",
            "run": 48941261611, "activation": "e18f03d7f0dd441784fff76e864e0a0c4126fc1f",
            "audit_sha256": "d4fdb6669f15469693d07bec5094b5a2a02019ab4151c25926dd55a9637a0f0a",
            "original_to_accepted_docs_only_bindings": accepted_dependency_bindings,
            "singleton05_exact_binding": leaves[-1]["previously_accepted_docs_only_copy"],
            "released_checkpoint": "d2bc55dac30596ae3b0bd86d7c75d388eec019e7",
            "does_not_close_new_leaves03_04": True},
        "limits": ["Only static original source identities, types, case splits, trace references, offsets and counts were audited.",
            "No finite computational equality, new theorem, namespace wrapper, or composition was evaluated in Lean.",
            "No runtime or memory prediction follows from counts or source sizes.",
            "Fresh narrow ownership must precede proof copies, gate construction, or CI.",
            "This is the same existing full packet; neither full990 nor publication has been claimed."],
        "new_proof_files": False, "new_gate": False, "new_claim": False,
        "new_ci": False, "lean_execution": False, "new_lemma_acceptance": False,
        "group_closed": False, "full_990_proved": False,
    }
    assert (P / "leaf-review.reference.py").read_bytes() == helper_raw
    (P / "preflight-report.json").write_bytes((json.dumps(report, indent=2) + "\n").encode())
    files = [{"path": str(x.relative_to(P)), **fp(x.read_bytes())}
             for x in sorted(P.rglob("*")) if x.is_file() and x.name != "staging-manifest.json" and "__pycache__" not in x.parts]
    manifest = {"session_id": SESSION, "status": report["status"], "files": files,
                "file_count": len(files), "total_bytes": sum(x["bytes"] for x in files),
                "new_proof_or_gate_or_claim_or_ci": False}
    (P / "staging-manifest.json").write_bytes((json.dumps(manifest, indent=2) + "\n").encode())
    print(json.dumps({"status": report["status"], "inventory": totals,
                      "leaves": [{"id": x["id"], "totals": x["totals"]} for x in leaves],
                      "report": fp((P / "preflight-report.json").read_bytes()),
                      "manifest": fp((P / "staging-manifest.json").read_bytes()),
                      "files": len(files), "bytes": manifest["total_bytes"]}, indent=2))


if __name__ == "__main__":
    main()
