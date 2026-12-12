"""Read-only continuation audit of existing original files, not a proof or CI run."""
from pathlib import Path
import hashlib
import importlib.util
import json
import re

P = Path(__file__).resolve().parent
SESSION = "sess-20261211-2255-82f0"


def fp(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}


def main():
    bindings = json.loads((P / "source-bindings.json").read_bytes())
    accepted_raw = (P / "accepted-case255-audit.reference.json").read_bytes()
    assert fp(accepted_raw)["sha256"] == "d4fdb6669f15469693d07bec5094b5a2a02019ab4151c25926dd55a9637a0f0a"
    accepted = json.loads(accepted_raw)
    assert accepted["complete"] and accepted["external_artifact_authenticated"] and accepted["failure"] is None
    assert accepted["stock_sequence_accepted"] and accepted["strict_native_sequence_accepted"]
    rows = {x["id"]: x for x in bindings["files"]}
    spec = importlib.util.spec_from_file_location("frozen_leaf_review", P / "leaf-review.reference.py")
    helper = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(helper)
    helper.P = P
    prior = {x["index"]: x for x in json.loads((P / "prior-cases.reference.json").read_bytes())["cases"]}
    root_ns = rows["reduction00"]["imports"][0].replace("OMAReductions.", "OMA.", 1)
    leaves = [helper.inspect_leaf(rows[x], root_ns, prior) for x in ("leaf03", "leaf04", "leaf05")]
    mid = rows["reduction02"]
    quad = rows["reduction00"]
    for x in (mid, quad):
        assert fp((P / "originals" / (x["id"] + ".lean")).read_bytes()) == {k: x[k] for k in ("bytes", "sha256", "git_blob")}
    text = (P / "originals/reduction02.lean").read_text()
    declaration = "theorem main : H1 → H2 → H3 → " + mid["target"] + " := by"
    assert declaration in text
    hypotheses = [(n, int(a), int(b)) for n, a, b in re.findall(
        r"^def (H\d+) : Prop := ∀ i : Nat, (\d+) ≤ i → i < (\d+) → RawRefuted i$", text, re.M)]
    assert hypotheses == [("H1", 163, 222), ("H2", 222, 255), ("H3", 255, 256)]
    assert "by_cases bound1 : i < 222" in text and "by_cases bound2 : i < 255" in text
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
        "group_inventory": totals,
        "exact_composition": {"reducer": mid["theorem"], "target": mid["target"],
            "original_hypotheses": hypotheses, "original_declaration_and_body": body,
            "equation": mid["theorem"] + " (p03 : " + rows["leaf03"]["target"] + ") (p04 : " + rows["leaf04"]["target"] + ") (p05 : " + rows["leaf05"]["target"] + ") : " + mid["target"],
            "range": [163, 256], "cases": coverage,
            "remaining_quadrant_premise": [0, 163],
            "original_global_OMA_solution_collision": True,
            "requires_freshly_checked_unique_exports_and_composition": True},
        "accepted_reused_dependency": {"scope": "Exact Case255 root/quadrant/intermediate plus leaf05",
            "run": 48941261611, "activation": "e18f03d7f0dd441784fff76e864e0a0c4126fc1f",
            "audit_sha256": "d4fdb6669f15469693d07bec5094b5a2a02019ab4151c25926dd55a9637a0f0a",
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
    (P / "preflight-report.json").write_text(json.dumps(report, indent=2) + "\n")
    files = [{"path": str(x.relative_to(P)), **fp(x.read_bytes())}
             for x in sorted(P.rglob("*")) if x.is_file() and x.name != "staging-manifest.json" and "__pycache__" not in x.parts]
    manifest = {"session_id": SESSION, "status": report["status"], "files": files,
                "file_count": len(files), "total_bytes": sum(x["bytes"] for x in files),
                "new_proof_or_gate_or_claim_or_ci": False}
    (P / "staging-manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")
    print(json.dumps({"status": report["status"], "inventory": totals,
                      "leaves": [{"id": x["id"], "totals": x["totals"]} for x in leaves],
                      "report": fp((P / "preflight-report.json").read_bytes()),
                      "manifest": fp((P / "staging-manifest.json").read_bytes()),
                      "files": len(files), "bytes": manifest["total_bytes"]}, indent=2))


if __name__ == "__main__":
    main()
