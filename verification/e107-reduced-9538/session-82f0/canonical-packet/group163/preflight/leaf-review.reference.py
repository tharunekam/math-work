#!/usr/bin/env python3
"""Read-only source/inventory review; no Lean, generator, refutation, Git, or CI execution."""
from pathlib import Path
import hashlib
import json
import re

P = Path(__file__).resolve().parent
SESSION = "sess-20261211-2255-82f0"


def fp(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}


def load(name):
    return json.loads((P / name).read_bytes())


def natural(token):
    return int(token, 16) if token.startswith("0x") else int(token)


def without_comments(text):
    """Strip nested Lean block/line comments only for this literal-data source scan."""
    out, i, depth = [], 0, 0
    while i < len(text):
        if text.startswith("/-", i):
            depth += 1
            i += 2
        elif depth and text.startswith("-/", i):
            depth -= 1
            i += 2
        elif depth:
            out.append("\n" if text[i] == "\n" else " ")
            i += 1
        elif text.startswith("--", i):
            end = text.find("\n", i)
            i = len(text) if end < 0 else end
        else:
            out.append(text[i])
            i += 1
    assert depth == 0
    return "".join(out)


def inspect_leaf(row, root_ns, prior):
    raw = (P / "originals" / (row["id"] + ".lean")).read_bytes()
    assert fp(raw) == {key: row[key] for key in ("bytes", "sha256", "git_blob")}
    text = raw.decode()
    code = without_comments(text)
    assert re.findall(r"^import (\S+)\s*$", code, re.M) == row["imports"]
    assert text.count("/-!") == 0
    assert re.findall(r"^theorem ([^\s:]+) : ([^\n]+) := by$", code, re.M) == [("OMA.solution", row["target"])]
    assert re.findall(r"^(?:def|abbrev|theorem)\s+(\S+)", code, re.M) == ["OMA.solution"]
    forbidden = re.findall(r"\b(?:sorry|admit|axiom|native_decide)\b", code)
    assert forbidden == []
    assert not re.findall(r"^(?:namespace|open|export|attribute|instance|notation)\b", code, re.M)
    lo, hi = row["range"]
    cases = list(range(lo, hi))
    expected_alternatives = "have alternatives : " + " ∨ ".join("i = " + str(c) for c in cases) + " := by omega"
    assert expected_alternatives in code
    assert "rcases alternatives with " + " | ".join("rfl" for _ in cases) in code
    root_regex = re.escape(root_ns)
    calls = re.findall(r"have t(\d+) := " + root_regex +
                       r"\.trace_extend (\d+) (\d+) table(\d+) block(\d+)_(\d+) t(\d+) \(by decide \+kernel\)", code)
    finals = re.findall(r"exact " + root_regex +
                        r"\.trace_finalize (\d+) (\d+) table(\d+) t(\d+) \(by decide \+kernel\)", code)
    records = []
    for case in cases:
        block_defs = re.findall(r"private def block" + str(case) + r"_(\d+)\s*:\s*List Nat\s*:=\s*\[(.*?)\]", code, re.S)
        blocks = []
        for index, body in block_defs:
            tokens = [part.strip() for part in body.split(",") if part.strip()]
            assert all(re.fullmatch(r"0x[0-9a-fA-F]+|\d+", t) for t in tokens)
            blocks.append((int(index), [natural(t) for t in tokens]))
        assert [i for i, _ in blocks] == list(range(len(blocks)))
        assert all(0 < len(v) <= 32 for _, v in blocks)
        section = code[code.index("private def table" + str(case)):code.index("private def block" + str(case) + "_0")]
        pairs = re.findall(r"if j = (\d+) then \((0x[0-9a-fA-F]+|\d+), (0x[0-9a-fA-F]+|\d+)\)", section)
        assert [int(i) for i, _, _ in pairs] == list(range(len(pairs)))
        selected = [tuple(map(int, c)) for c in calls if int(c[1]) == case]
        assert len(selected) == len(blocks)
        offset = 9552
        for index, (call, (_, words)) in enumerate(zip(selected, blocks)):
            assert call == (index + 1, case, offset, case, case, index, index)
            offset += len(words)
        final = next(tuple(map(int, f)) for f in finals if int(f[0]) == case)
        assert final == (case, offset - 1, case, len(blocks))
        assert code.count(root_ns + ".trace_start " + str(case) + " table" + str(case)) == 1
        assert code.count(root_ns + ".refuted_iff_raw " + str(case) + " _ _ (by rfl) (by rfl)).mp") == 1
        record = {"index": case, "trace_extend_calls": len(blocks), "trace_finalize_calls": 1,
                  "words": sum(len(words) for _, words in blocks), "table_chunks": len(pairs),
                  "first_trace_id": 9552, "final_empty_id": offset - 1,
                  "decide_kernel_goals": len(blocks) + 1,
                  "block_word_counts": [len(words) for _, words in blocks],
                  "max_instruction_word_bits": max(v.bit_length() for _, words in blocks for v in words),
                  "max_packed_table_integer_bits": max(natural(x).bit_length() for _, a, b in pairs for x in (a, b)),
                  "source_call_dependencies_offsets_and_case_names_exact": True}
        assert record["trace_extend_calls"] == prior[case]["blocks"]
        assert record["words"] == prior[case]["words"]
        assert record["table_chunks"] == prior[case]["chunks"]
        assert record["final_empty_id"] == prior[case]["final_id"]
        records.append(record)
    assert len(calls) == sum(r["trace_extend_calls"] for r in records)
    assert len(finals) == len(cases)
    goals = sum(r["decide_kernel_goals"] for r in records)
    assert text.count("(by decide +kernel)") == goals
    start = raw.index(b"/-")
    end = raw.index(b"-/", start) + 2
    modeled = raw[:start + 2] + b"!" + raw[start + 2:]
    assert modeled.replace(b"/-!", b"/-", 1) == raw
    return {"id": row["id"], "source_row": row, "actual_original": fp(raw),
            "local_original": "originals/" + row["id"] + ".lean",
            "imports_verified": True, "public_theorem": "OMA.solution", "public_type": row["target"],
            "explicit_reduction_premises": 0, "case_range_half_open": row["range"],
            "case_split_text": expected_alternatives, "credit_header": raw[start:end].decode(),
            "module_docstring_count": 0,
            "hypothetical_docs_only_change": {"inserted_byte": "!", "byte_offset": start + 2,
                "modeled": fp(modeled), "inverse_exact": True, "proof_copy_written": False},
            "comment_aware_forbidden_tokens": forbidden,
            "preserved_attribution_contains_non_declaration_axiom_word": "axiom" in raw[start:end].decode(),
            "cases": records,
            "totals": {"cases": len(cases), "trace_start": len(cases), "trace_extend": len(calls),
                       "trace_finalize": len(finals), "decide_kernel_goals": goals,
                       "words": sum(r["words"] for r in records), "table_chunks": sum(r["table_chunks"] for r in records)},
            "source_statics_only": True, "any_computational_equality_executed": False}


def main():
    source_bindings = load("source-bindings.json")
    rows = {r["id"]: r for r in source_bindings["files"]}
    mid = rows["reduction05"]
    mid_raw = (P / "originals/reduction05.lean").read_bytes()
    assert fp(mid_raw) == {key: mid[key] for key in ("bytes", "sha256", "git_blob")}
    mid_text = mid_raw.decode()
    mid_ns = mid["module"].replace("OMAReductions.", "OMA.", 1)
    quadrant_ns = mid["target"].rsplit(".", 1)[0]
    root_ns = quadrant_ns.rsplit("_H2_R2", 1)[0]
    prior = {r["index"]: r for r in load("prior-audit.reference.json")["cases"]}
    reviewed = [inspect_leaf(rows[rid], root_ns, prior) for rid in ("leaf10", "leaf11")]
    old12_raw = (P / "leaf12-preflight.reference.json").read_bytes()
    assert fp(old12_raw)["sha256"] == "a5c92d0caafd7412fcc2d57708304254a6dd2204a057ef6f6e8ffec38afdc5a8"
    old12 = json.loads(old12_raw)
    old12_cases = old12["actual_source_computational_inventory"]["cases"]
    assert [r["index"] for r in old12_cases] == [373, 374, 375]
    assert next(r for r in old12["sources"] if r["id"] == "leaf12")["actual"] == {
        k: rows["leaf12"][k] for k in ("bytes", "sha256", "git_blob")}
    hypotheses = [{"name": name, "lower_inclusive": int(lo), "upper_exclusive": int(hi),
                   "raw_text": full} for full, name, lo, hi in re.findall(
                       r"^(def (H\d+) : Prop := ∀ i : Nat, (\d+) ≤ i → i < (\d+) → RawRefuted i)$", mid_text, re.M)]
    assert [(h["name"], h["lower_inclusive"], h["upper_exclusive"]) for h in hypotheses] == [
        ("H1", 366, 371), ("H2", 371, 373), ("H3", 373, 376)]
    declaration = "theorem main : H1 → H2 → H3 → " + mid["target"] + " := by"
    assert declaration in mid_text
    start = mid_text.index(declaration)
    end = mid_text.index("\nend ", start)
    reducer_body = mid_text[start:end].rstrip()
    assert "by_cases bound1 : i < 371" in reducer_body and "by_cases bound2 : i < 373" in reducer_body
    assert all(rows["leaf" + str(i)]["imports"] == [mid["module"]] for i in (10, 11, 12))
    intervals = [rows["leaf" + str(i)]["range"] for i in (10, 11, 12)]
    coverage = [i for lo, hi in intervals for i in range(lo, hi)]
    assert coverage == list(range(366, 376)) and len(set(coverage)) == 10
    group = {
        "cases": 10,
        "trace_extend": sum(r["totals"]["trace_extend"] for r in reviewed) + 68,
        "trace_finalize": sum(r["totals"]["trace_finalize"] for r in reviewed) + 3,
        "decide_kernel_goals": sum(r["totals"]["decide_kernel_goals"] for r in reviewed) + 71,
        "words": sum(r["totals"]["words"] for r in reviewed) + 2119,
        "table_chunks": sum(r["totals"]["table_chunks"] for r in reviewed) + 35,
    }
    assert group == {"cases": 10, "trace_extend": 169, "trace_finalize": 10,
                     "decide_kernel_goals": 179, "words": 5250, "table_chunks": 88}
    report = {
        "schema": "e107-group366-read-only-continuation-preflight-v1", "session_id": SESSION,
        "status": "STATIC_SOURCE_REVIEW_NO_LEAN_ACCEPTANCE_NO_NEW_CLAIM",
        "source_snapshot_commit": source_bindings["source_commit"],
        "scope": "Only the remaining original leaf10/leaf11 providers and the exact reducer05 composition for [366,376).",
        "source_bindings": {"path": "source-bindings.json", **fp((P / "source-bindings.json").read_bytes())},
        "leaves_read_in_full": reviewed,
        "leaf12_reused_frozen_review": {"path": "leaf12-preflight.reference.json", **fp(old12_raw),
            "source_row": rows["leaf12"], "cases": old12_cases,
            "trace_extend": 68, "trace_finalize": 3, "decide_kernel_goals": 71,
            "formal_acceptance_claimed": False},
        "exact_composition": {
            "reducer_source": mid, "local_original": "originals/reduction05.lean",
            "public_hypotheses": hypotheses, "exact_original_declaration_and_body": reducer_body,
            "R_alias_for_explanation_only": mid_ns, "Q_alias_for_explanation_only": quadrant_ns,
            "premise_bindings": [{"placeholder": "p" + str(i), "leaf": "leaf" + str(i),
                                  "exact_type": rows["leaf" + str(i)]["target"]} for i in (10, 11, 12)],
            "application_equation": mid["theorem"] + " p10 p11 p12 : " + mid["target"],
            "short_equation": "R.main (p10 : R.H1) (p11 : R.H2) (p12 : R.H3) : Q.H2",
            "equation_is_source_design_not_a_generated_or_checked_Lean_declaration": True,
            "result_half_open_interval": [366, 376], "exact_once_indices": coverage,
            "remaining_quadrant_premises": [[256, 366], [376, 434], [434, 512]],
            "registered_H2_or_whole_990_result": False,
            "private_RawRefuted_transport": "The original main changes the target to its private RawRefuted and splits at371/373; no new transport theorem is proposed.",
            "collision": "All three original leaves export the same global OMA.solution. They cannot simply be imported together. A separately claimed unique-export transformation and fresh checks would be required before an actual combined module.",
            "namespace_design_status": "UNVERIFIED_FUTURE_DESIGN; no wrapper copies generated here."},
        "group_source_inventory": group,
        "source_size": {
            "new_original_leaves_bytes": sum(rows[r]["bytes"] for r in ("leaf10", "leaf11")),
            "all_three_original_leaves_bytes": sum(rows[r]["bytes"] for r in ("leaf10", "leaf11", "leaf12")),
            "group_with_original_reducer_bytes": mid["bytes"] + sum(rows[r]["bytes"] for r in ("leaf10", "leaf11", "leaf12")),
            "stock_per_file_cap_from_bound_existing_preflight": 524288,
            "hypothetical_docs_only_headroom": {r["id"]: 524288 - r["actual_original"]["bytes"] - 1 for r in reviewed}},
        "bounded_next_steps_not_executed": [
            "Wait for authenticated Case373 result and preserve its exact accepted Root/Quadrant/Intermediate dependencies if successful.",
            "Obtain a fresh narrow ownership/readback for leaf10/leaf11 completion before any module-documentation copy, new gate, or CI.",
            "Preserve isolated stock verification, actual parent type and all genuine computational goals for each leaf; each uses the same genuine intermediate import.",
            "Only after exact leaf acceptance, reserve and separately verify a collision-free combined-module design; original stock checks remain necessary.",
            "Freshly compile/kernel-check the composition and independently check exact Q.H2 plus its axioms; do not infer this final join from successful per-leaf runs alone."
        ],
        "risk_and_limits": {
            "canonical_runtime_for_leaf10_or_leaf11_measured": False,
            "timing_inference": "Leaf10 has71 goals like leaf12 but different integer sizes and trace structure; equal goal counts do not imply equal runtime. Leaf11 has37 goals. No deadline/resource acceptance is predicted.",
            "static_checks": "Exact source hashes, literal imports/types, disjoint range partition, trace names/offsets/dependencies and counts were checked. No trace equality, SAT/refutation, Lean theorem, or compiled object was validated.",
            "credits": "Both exact original attribution blocks are preserved, including the explanatory axiom word in a comment; code-token scanning excludes comments.",
            "no_proof_source_edit": True, "no_repaired_proof_copy": True, "no_new_gate": True,
            "no_claim": True, "no_Lean": True, "no_CI": True, "no_artifact_download": True,
            "no_Git_mutation": True, "no_registered_or_full_problem_acceptance": True,
            "Case373_and_Case255_sources_and_gates_unchanged": True},
    }
    output = P / "preflight-report.json"
    output.write_bytes((json.dumps(report, indent=2, ensure_ascii=False) + "\n").encode())
    print(json.dumps({"report": fp(output.read_bytes()), "new_leaves": [{"id": x["id"], "totals": x["totals"]} for x in reviewed],
                      "group": group, "size": report["source_size"]}, indent=2))


if __name__ == "__main__":
    main()
