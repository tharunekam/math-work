#!/usr/bin/env python3
"""Bind the peer-owned fourth-quadrant source without changing it or running Lean."""
from pathlib import Path
import ast
import datetime
import hashlib
import json
import re
import subprocess

HERE = Path(__file__).resolve().parent
GROUP = HERE.parents[1]
REPO = GROUP.parents[3]
PEER_COMMIT = "19e49a62a29d8db737a4f3144834053b67e4be17"
PEER_PATH = "lemmas/E107Session8f15/PacketGroups/Group883/Quadrant.lean"
ROOT = "OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R2"
NS = ROOT + "_H4_R2"


def identity(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}


def git_bytes(commit, path):
    return subprocess.check_output(["git", "-C", str(REPO), "show", commit + ":" + path])


def main():
    owned_review_raw = (GROUP / "source-review/review.json").read_bytes()
    assert identity(owned_review_raw)["sha256"] == "70f9d756c40fe6b2bee648a6b69bd3e817f679a6598441c83dba9f8142ceafef"
    owned_review = json.loads(owned_review_raw)
    source_script = (GROUP / "source-review/review_sources.py").read_bytes()
    assert identity(source_script) == owned_review["review_script"]
    selected = [n for n in ast.parse(source_script).body if isinstance(n, ast.FunctionDef) and n.name == "without_comments"]
    assert len(selected) == 1
    helper = {}
    exec(compile(ast.Module(body=selected, type_ignores=[]), "reviewed_comment_scanner_only", "exec"), helper)
    readback_raw = (GROUP / "provenance/peer-quadrant-native-readback.json").read_bytes()
    readback = json.loads(readback_raw)
    manifest_raw = (GROUP / "source-manifest.json").read_bytes()
    assert identity(manifest_raw) == owned_review["source_manifest"]
    manifest = json.loads(manifest_raw)
    pending = next(x for x in manifest["read_only_prerequisites"] if x["path"] == PEER_PATH)
    assert pending["owner"] == "sess-20261214-0409-8f15" and pending["read_only"] is True
    assert pending["status"] == "AWAITING_PEER_SOURCE_CHECKPOINT" and pending["source_commit"] is None
    original_row = manifest["read_only_original_references"][0]
    original = git_bytes(original_row["source_commit"], original_row["path"])
    assert identity(original) == {k: original_row[k] for k in ("bytes", "sha256", "git_blob")}
    peer = git_bytes(PEER_COMMIT, PEER_PATH)
    assert peer == (REPO / PEER_PATH).read_bytes()
    assert identity(peer) == {"bytes": 98846, "sha256": "5c288d80850df9bcf38f0e7d98f7173f54b9ecf00f515dc9bc3d004019bc1908",
                              "git_blob": "8924f77ea9437107efc70c1f58cdbba11f53800c"}
    assert readback["source_commit"] == PEER_COMMIT and readback["path"] == PEER_PATH
    assert identity(peer) == {k: readback[k] for k in ("bytes", "sha256", "git_blob")}
    at = original.index(b"/-") + 2
    assert at == 84 and peer == original[:at] + b"!" + original[at:]
    code = helper["without_comments"](peer)
    imports = re.findall(r"^import ([A-Za-z0-9_.]+)$", code, re.M)
    assert imports == [ROOT.replace("OMA.", "OMAReductions.", 1)]
    assert re.findall(r"^namespace (\S+)$", code, re.M) == [NS]
    assert re.findall(r"^end (\S+)$", code, re.M) == [NS]
    assert re.findall(r"^def (H\d+) : Prop", code, re.M) == ["H1", "H2"]
    assert "def H1 : Prop := ∀ i : Nat, 768 ≤ i → i < 883 → RawRefuted i" in code
    assert "def H2 : Prop := ∀ i : Nat, 883 ≤ i → i < 990 → RawRefuted i" in code
    signature = "theorem main : H1 → H2 → " + ROOT + ".H4 := by"
    assert signature in code
    tail = [x.strip() for x in code[code.index(signature):].splitlines() if x.strip()]
    assert tail == [signature, "intro h1 h2 i hlo hhi",
                    "apply (" + ROOT + ".refuted_iff_raw i packedCopy validWordsCopy (by rfl) (by rfl)).mpr",
                    "change RawRefuted i", "by_cases bound1 : i < 883", "· exact h1 i (by omega) bound1",
                    "exact h2 i (by omega) hhi", "end " + NS]
    assert not re.search(r"\b(?:sorry|sorryAx|admit|axiom|constant|unsafe|native_decide|run_tac|run_elab|implemented_by|extern|macro|syntax|elab|initialize|builtin_initialize)\b|#(?:eval|reduce|check|print)\b", code)
    intermediate = (REPO / "lemmas/E107Session8738/PacketGroups/Group768/Intermediate.lean").read_bytes()
    reconstruction = lambda b: b[b.index(b"private def packedCopy"):b.index(b"def H1 : Prop")]
    assert reconstruction(peer) == reconstruction(intermediate)
    literal = NS + ".H1 → " + NS + ".H2 → " + ROOT + ".H4"
    source = {"path": PEER_PATH, "source_commit": PEER_COMMIT, **identity(peer), "read_only": True}
    report = {
        "status": "PEER_QUADRANT_SOURCE_REVIEW_PASS_CURRENT_LINT_PENDING",
        "reviewer": "/root/audit_prs", "session_id": "sess-20261214-0409-8738",
        "reviewed_at_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "source": source, "peer_owner": pending["owner"], "peer_scope": pending["scope"],
        "source_manifest": identity(manifest_raw), "owned_source_review": identity(owned_review_raw),
        "native_readback": identity(readback_raw), "review_script": identity(Path(__file__).read_bytes()),
        "original": {"path": original_row["path"], "source_commit": original_row["source_commit"], **identity(original)},
        "sole_change": {"inserted_byte": "!", "offset": 84}, "exact_byte_inverse": True,
        "all_original_proof_certificate_credit_and_public_declaration_bytes_preserved": True,
        "module": NS.replace("OMA.", "OMAReductions.", 1), "namespace": NS, "imports": imports,
        "theorem": NS + ".main", "target": ROOT + ".H4", "literal_type": literal, "hypothesis_count": 2,
        "ranges": [[768, 883], [883, 990]],
        "upstream_path": "reductions/" + Path(original_row["path"]).name,
        "raw_reconstruction_and_predicate_match_owned_intermediate": True,
        "forbidden_code_hits": [], "under_524288_byte_source_cap": True,
        "historical_pending_manifest_preserved": True,
        "peer_source_edited_copied_or_claimed_by_reviewer": False,
        "ownership_transferred": False, "Lean_executed": False, "kernel_acceptance_claimed": False,
        "full_fourth_quadrant_proved": False, "all_990_proved": False,
        "next_step": "Run current static lint on all six exact sources using this immutable peer source, then require the unchanged stock and fresh native compiler/kernel gates."}
    target = HERE / "review.json"
    target.write_text(json.dumps(report, indent=2, ensure_ascii=False) + "\n")
    print(json.dumps({"status": report["status"], "report": str(target.relative_to(REPO)), **identity(target.read_bytes())}))


if __name__ == "__main__":
    main()
