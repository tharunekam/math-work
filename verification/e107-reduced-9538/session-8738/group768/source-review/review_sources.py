#!/usr/bin/env python3
"""Authenticate the eight claimed Group768 sources; no Lean execution or peer edit."""
from pathlib import Path
import datetime
import hashlib
import json
import re
import subprocess

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[4]
GROUP = HERE.parent
CLAIM = "430b2d76cd953ad1cdadbd62f4248567b7d631cb"
ORIGINALS = "24be962169a4bca021bc76d4bea34939d75bedc7"
BANK = "b6e1c930043bbd5dbd883a7db46735e5ce6b2135"
SOURCE_ROOT = "lemmas/E107Session8738/PacketGroups/Group768"
ROOT = "OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R2"
QUADRANT = ROOT + "_H4_R2"
INTERMEDIATE = QUADRANT + "_H1_R1"
RANGES = [(768, 793), (793, 823), (823, 883)]
PEER_PATH = "lemmas/E107Session8f15/PacketGroups/Group883/Quadrant.lean"


def identity(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}


def git_bytes(ref, path):
    return subprocess.check_output(["git", "-C", str(REPO), "show", ref + ":" + path])


def verify(raw, row):
    assert identity(raw) == {k: row[k] for k in ("bytes", "sha256", "git_blob")}


def without_comments(raw):
    text = raw.decode("utf-8")
    out, pos, depth = [], 0, 0
    while pos < len(text):
        pair = text[pos:pos + 2]
        if depth:
            if pair == "/-":
                depth += 1
                out.extend("  ")
                pos += 2
            elif pair == "-/":
                depth -= 1
                out.extend("  ")
                pos += 2
            else:
                out.append("\n" if text[pos] == "\n" else " ")
                pos += 1
        elif pair == "/-":
            depth = 1
            out.extend("  ")
            pos += 2
        elif pair == "--":
            stop = text.find("\n", pos)
            if stop < 0:
                stop = len(text)
            out.extend(" " * (stop - pos))
            pos = stop
        else:
            assert text[pos] != '"', "Unexpected string literal outside comments"
            out.append(text[pos])
            pos += 1
    assert depth == 0
    return "".join(out)


def lines(raw):
    return [x.strip() for x in without_comments(raw).splitlines() if x.strip()]


def imports(raw):
    return re.findall(r"^import ([A-Za-z0-9_.]+)$", without_comments(raw), re.M)


def main():
    claim_raw = (GROUP / "claim.json").read_bytes()
    manifest_raw = (GROUP / "source-manifest.json").read_bytes()
    assert identity(claim_raw)["sha256"] == "62adb60f13a2f71369edfa8774a8e83558201581971609e69fe4943461a8b97a"
    assert identity(manifest_raw)["sha256"] == "323866ad5c3a439e382808d802fc2b491fa7f8950dc012598becc99b7d740ec1"
    claim, manifest = json.loads(claim_raw), json.loads(manifest_raw)
    assert claim_raw == git_bytes(CLAIM, str((GROUP / "claim.json").relative_to(REPO)))
    assert manifest["claim_commit"] == CLAIM and manifest["claim_sha256"] == identity(claim_raw)["sha256"]
    assert manifest["original_source_commit"] == ORIGINALS
    assert manifest["original_bank_checkpoint"] == claim["original_bank_checkpoint"] == BANK
    assert manifest["status"] == "PREPARED_PENDING_PEER_QUADRANT_BINDING_AND_EXACT_LEAN_CHECKS"
    assert manifest["exact_interval"] == claim["exact_interval"] == [768, 883]
    assert manifest["conditional_quadrant_interval"] == [768, 990]
    assert manifest["other_quadrant_premises_not_discharged"] == [[883, 990]]
    assert claim["original_leaf_numbers"] == [30, 31, 32]
    assert claim["original_leaf_intervals"] == [list(x) for x in RANGES]
    for key in ("new_lean_execution", "group_proved", "full_quadrant_proved", "all_990_proved", "publication_performed"):
        assert claim[key] is manifest[key] is False
    assert manifest["peer_quadrant_source_written_or_claimed"] is False
    assert manifest["pending_read_only_prerequisites"] == [PEER_PATH]
    assert not (REPO / SOURCE_ROOT / "Quadrant.lean").exists()
    rows = {r["id"]: r for r in manifest["written_sources"]}
    expected_ids = {"intermediate", "closure"} | {kind + str(n) for n in range(30, 33) for kind in ("leaf", "wrapper")}
    assert len(manifest["written_sources"]) == 8 and set(rows) == expected_ids
    assert {str(Path(r["path"]).relative_to(SOURCE_ROOT)) for r in rows.values()} == set(claim["owned_sources"])
    source_bytes, source_reviews = {}, []
    forbidden = re.compile(r"\b(?:sorry|sorryAx|admit|axiom|constant|unsafe|native_decide|run_tac|run_elab|implemented_by|extern|macro|syntax|elab|initialize|builtin_initialize)\b|#(?:eval|reduce|check|print)\b")
    for row in manifest["written_sources"]:
        path = REPO / row["path"]
        assert row["path"].startswith(SOURCE_ROOT + "/") and not path.is_symlink()
        raw = path.read_bytes()
        verify(raw, row)
        assert len(raw) <= 524288
        code = without_comments(raw)
        assert not forbidden.search(code)
        assert imports(raw) == row["imports"]
        assert re.findall(r"^set_option (.+)$", code, re.M) in ([], ["maxHeartbeats 0 in", "maxRecDepth 65536 in"])
        source_bytes[row["id"]] = raw
        source_reviews.append({"id": row["id"], "path": row["path"], **identity(raw),
                               "imports": imports(raw), "forbidden_code_hits": [], "under_source_cap": True})
    originals, original_reviews = {}, []
    assert len(claim["frozen_inputs"]) == 5
    for row in claim["frozen_inputs"]:
        original = git_bytes(ORIGINALS, row["path"])
        verify(original, row)
        assert original == git_bytes(BANK, row["path"]) == git_bytes(CLAIM, row["path"])
        originals[row["id"]] = original
        declarations = [x for x in original.decode().splitlines() if x.startswith("namespace ")
                        or re.match(r"^def H\d+ : Prop", x) or x.startswith("theorem main") or x.startswith("theorem OMA.solution")]
        assert declarations == row["contract_declarations"]
        record = {"id": row["id"], "source_path": row["path"], **identity(original),
                  "matches_claim_original_and_bank_git_objects": True}
        if row["id"] == "quadrant":
            assert row["id"] not in rows
            record.update(read_only_original_reference=True, actual_peer_source_review_is_separate=True)
        else:
            actual = source_bytes[row["id"]]
            at = original.index(b"/-") + 2
            assert b"/-!" not in original
            assert actual == original[:at] + b"!" + original[at:]
            assert rows[row["id"]]["insertion_offset"] == at
            parent = QUADRANT if row["id"] == "intermediate" else INTERMEDIATE
            assert imports(actual) == [parent.replace("OMA.", "OMAReductions.", 1)]
            record.update(only_inserted_byte="!", insertion_offset=at, exact_inverse=True,
                          all_original_proof_data_and_credit_bytes_preserved=True)
        original_reviews.append(record)
    assert {x["id"] for x in manifest["read_only_original_references"]} == {"quadrant"}
    assert manifest["read_only_original_references"][0]["source_written_by_this_builder"] is False
    verify(originals["quadrant"], manifest["read_only_original_references"][0])

    intermediate = source_bytes["intermediate"]
    ic = without_comments(intermediate)
    assert re.findall(r"^namespace (\S+)$", ic, re.M) == [INTERMEDIATE]
    assert re.findall(r"^end (\S+)$", ic, re.M) == [INTERMEDIATE]
    assert re.findall(r"^def (H\d+) : Prop", ic, re.M) == ["H1", "H2", "H3"]
    for i, (lo, hi) in enumerate(RANGES, 1):
        assert f"def H{i} : Prop := ∀ i : Nat, {lo} ≤ i → i < {hi} → RawRefuted i" in ic
    signature = "theorem main : H1 → H2 → H3 → " + QUADRANT + ".H1 := by"
    expected_tail = [signature, "intro h1 h2 h3 i hlo hhi", "change RawRefuted i",
                     "by_cases bound1 : i < 793", "· exact h1 i (by omega) bound1",
                     "by_cases bound2 : i < 823", "· exact h2 i (by omega) bound2",
                     "exact h3 i (by omega) hhi", "end " + INTERMEDIATE]
    actual_lines = lines(intermediate)
    assert actual_lines[actual_lines.index(signature):] == expected_tail
    literal = " → ".join([INTERMEDIATE + ".H" + str(i) for i in range(1, 4)] + [QUADRANT + ".H1"])
    assert rows["intermediate"]["literal_type"] == literal and rows["intermediate"]["hypothesis_count"] == 3
    reconstruction = lambda b: b[b.index(b"private def packedCopy"):b.index(b"def H1 : Prop")]
    assert reconstruction(intermediate) == reconstruction(originals["quadrant"])
    qc = without_comments(originals["quadrant"])
    assert "theorem main : H1 → H2 → " + ROOT + ".H4 := by" in qc
    assert "def H1 : Prop := ∀ i : Nat, 768 ≤ i → i < 883 → RawRefuted i" in qc
    assert "def H2 : Prop := ∀ i : Nat, 883 ≤ i → i < 990 → RawRefuted i" in qc

    wrappers, all_cases = [], []
    for index, (number, bounds) in enumerate(zip(range(30, 33), RANGES), 1):
        ident = str(number)
        leaf, wrapper = source_bytes["leaf" + ident], source_bytes["wrapper" + ident]
        namespace = "E107Group768Leaf" + ident + "_8738"
        prefix, suffix = ("\nnamespace " + namespace + "\n").encode(), ("\nend " + namespace + "\n").encode()
        assert wrapper.count(prefix) == 1 and wrapper.endswith(suffix)
        assert wrapper[:-len(suffix)].replace(prefix, b"", 1) == leaf
        at = wrapper.index(prefix)
        assert leaf[:at].rstrip().endswith(b"-/")
        assert lines(leaf[:at]) == ["import " + imports(leaf)[0]]
        wc, lc = without_comments(wrapper), without_comments(leaf)
        assert re.findall(r"^namespace (\S+)$", wc, re.M) == [namespace]
        assert re.findall(r"^end (\S+)$", wc, re.M) == [namespace]
        assert not re.search(r"^\s*(?:namespace|end|section|open|export|variable)\b", lc, re.M)
        target = INTERMEDIATE + ".H" + str(index)
        assert re.findall(r"^theorem (.*)$", lc, re.M) == ["OMA.solution : " + target + " := by"]
        expected = list(range(*bounds))
        tables = list(map(int, re.findall(r"^private def table([0-9]+) :", lc, re.M)))
        starts = list(map(int, re.findall(r"\.trace_start ([0-9]+) ", lc)))
        finalizers = list(map(int, re.findall(r"\.trace_finalize ([0-9]+) ", lc)))
        bridges = list(map(int, re.findall(r"\.refuted_iff_raw ([0-9]+) ", lc)))
        alternative = re.search(r"have alternatives : ([^\n]+) := by omega", lc).group(1)
        cases = list(map(int, re.findall(r"i = ([0-9]+)", alternative)))
        assert tables == starts == finalizers == bridges == cases == expected
        all_cases.extend(expected)
        assert rows["leaf" + ident]["target"] == rows["wrapper" + ident]["target"] == target
        assert rows["wrapper" + ident]["theorem"] == namespace + ".OMA.solution"
        assert rows["wrapper" + ident]["namespace"] == namespace
        assert rows["leaf" + ident]["hypothesis_count"] == rows["wrapper" + ident]["hypothesis_count"] == 0
        wrappers.append({"id": "wrapper" + ident, "namespace": namespace, "target": target,
                         "theorem": namespace + ".OMA.solution", "range": list(bounds), "case_count": len(expected),
                         "exact_namespace_inverse_after_imports_and_credit_comment": True,
                         "tables_alternatives_starts_finalizers_and_bridges_exact": True})
    assert all_cases == list(range(768, 883))
    expected_closure = ["import E107Group768ValidationLeaf" + str(i) + "_8738" for i in range(30, 33)]
    expected_closure += ["namespace E107Group768_8738", "theorem closed : " + QUADRANT + ".H1 :=", INTERMEDIATE + ".main"]
    expected_closure += ["E107Group768Leaf" + str(i) + "_8738.OMA.solution" for i in range(30, 33)]
    expected_closure += ["end E107Group768_8738"]
    assert lines(source_bytes["closure"]) == expected_closure
    assert rows["closure"]["target"] == rows["closure"]["literal_type"] == QUADRANT + ".H1"
    assert rows["closure"]["theorem"] == "E107Group768_8738.closed" and rows["closure"]["hypothesis_count"] == 0
    root, pending = manifest["read_only_prerequisites"]
    root_raw = git_bytes(root["source_commit"], root["path"])
    verify(root_raw, root)
    assert root_raw == (REPO / root["path"]).read_bytes()
    assert root["sha256"] == "e1ad997a5e1c281e0af7dec198350da35de60b5804e46e5f74320f94f5e0a1f2"
    assert pending["path"] == PEER_PATH and pending["owner"] == "sess-20261214-0409-8f15"
    assert pending["status"] == "AWAITING_PEER_SOURCE_CHECKPOINT" and pending["read_only"] is True
    assert all(pending[k] is None for k in ("source_commit", "bytes", "sha256", "git_blob"))
    assert pending["expected_original_sha256"] == identity(originals["quadrant"])["sha256"]

    report = {
        "status": "OWNED_SOURCE_REVIEW_PASS_PEER_QUADRANT_BINDING_SEPARATE", "reviewer": "/root/audit_prs",
        "session_id": "sess-20261214-0409-8738", "reviewed_at_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "claim_commit": CLAIM, "original_source_commit": ORIGINALS, "original_bank_checkpoint": BANK,
        "claim": identity(claim_raw), "source_manifest": identity(manifest_raw),
        "review_script": identity(Path(__file__).read_bytes()), "originals": original_reviews,
        "owned_sources": source_reviews, "wrappers": wrappers,
        "unconditional_closure": "E107Group768_8738.closed : " + QUADRANT + ".H1",
        "intermediate_literal_type": literal, "all_three_original_premises_supplied_in_order": True,
        "original_reconstruction_data_and_raw_predicate_byte_identical": True,
        "exact_interval": [768, 883], "case_count": 115, "largest_source_bytes": max(x["bytes"] for x in source_reviews),
        "read_only_root": {"path": root["path"], "source_commit": root["source_commit"], **identity(root_raw)},
        "peer_fourth_quadrant_original_reference_authenticated": True,
        "peer_quadrant_owned_by_other_session": True,
        "historical_manifest_peer_binding_is_explicitly_pending": True,
        "peer_source_copied_authored_or_claimed_by_reviewer": False,
        "peer_actual_source_binding_review_required_separately": True,
        "conditional_quadrant_premise_count": 2, "other_quadrant_premises_not_discharged": [[883, 990]],
        "anticipated_gate_counts": {"stock_stages": 6, "source_modules": 10, "strict_compiler_fresh_kernel_pairs": 14,
                                    "literal_types": 16, "named_axiom_reports": 28, "positioned_messages": 56, "commands": 34},
        "stock_hypothesis_counts": [4, 2, 3, 0, 0, 0],
        "Lean_executed": False, "new_Lean_acceptance_claimed": False,
        "group768_proved": False, "full_fourth_quadrant_proved": False,
        "all_990_proved": False, "publication_performed": False,
        "limitations": ["Source-byte and exact-contract authentication only; no elaboration or kernel result.",
                        "The actual peer-owned quadrant needs a separate immutable binding and full current lint before gate activation.",
                        "The companion fourth-quadrant [883,990) premise is outside this session's claimed proof scope."]}
    target = HERE / "review.json"
    target.write_text(json.dumps(report, indent=2, ensure_ascii=False) + "\n")
    print(json.dumps({"status": report["status"], "report": str(target.relative_to(REPO)), **identity(target.read_bytes())}))


if __name__ == "__main__":
    main()
