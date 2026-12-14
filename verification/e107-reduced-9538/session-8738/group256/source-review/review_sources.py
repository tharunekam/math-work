#!/usr/bin/env python3
"""Independent read-only Group256 source authentication; does not execute Lean."""
from pathlib import Path
import datetime
import hashlib
import json
import re
import subprocess

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[4]
EVIDENCE = HERE.parent
CLAIM = "8f83c5658fc8c767bd6a825dbb3789d22f36cd8c"
BANK = "b6e1c930043bbd5dbd883a7db46735e5ce6b2135"
EXPECTED_MANIFEST_SHA256 = "9650ad89c9497a6382507a70c84401a4b5da7e294ba06175668dfbd1c64d4fb6"
SOURCE_ROOT = "lemmas/E107Session8738/PacketGroups/Group256"
ROOT_NS = "OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R2"
QUADRANT = ROOT_NS + "_H2_R2"
INTERMEDIATE = QUADRANT + "_H1_R1"
RANGES = [(256, 292), (292, 312), (312, 360), (360, 366)]


def identity(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}


def from_git(ref, path):
    return subprocess.check_output(["git", "-C", str(REPO), "show", ref + ":" + path])


def without_comments(raw):
    """Small independent scanner for these sources; rejects code string literals."""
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


def syntax_lines(raw):
    return [line.strip() for line in without_comments(raw).splitlines() if line.strip()]


def imports(raw):
    return re.findall(r"^import ([A-Za-z0-9_.]+)$", without_comments(raw), re.M)


def verify_identity(raw, record):
    assert identity(raw) == {k: record[k] for k in ("bytes", "sha256", "git_blob")}


def main():
    manifest_raw = (EVIDENCE / "source-manifest.json").read_bytes()
    assert hashlib.sha256(manifest_raw).hexdigest() == EXPECTED_MANIFEST_SHA256
    manifest = json.loads(manifest_raw)
    claim_raw = (EVIDENCE / "claim.json").read_bytes()
    claim_path = str((EVIDENCE / "claim.json").relative_to(REPO))
    assert claim_raw == from_git(CLAIM, claim_path)
    claim = json.loads(claim_raw)
    assert claim["status"] == "CLAIMED"
    assert claim["session_id"] == "sess-20261214-0409-8738"
    assert claim["original_bank_checkpoint"] == BANK
    assert manifest["claim_commit"] == manifest["original_source_commit"] == CLAIM
    assert manifest["exact_interval"] == [256, 366]
    assert manifest["new_lean_execution"] is manifest["group_proved"] is manifest["all_990_proved"] is False
    assert manifest["publication_performed"] is False
    assert len(manifest["written_sources"]) == 10
    rows = {row["id"]: row for row in manifest["written_sources"]}
    expected_ids = {"intermediate", "closure"} | {kind + str(n).zfill(2) for n in range(6, 10) for kind in ("leaf", "wrapper")}
    assert set(rows) == expected_ids

    source_reviews, original_reviews = [], []
    forbidden = re.compile(r"\b(?:sorry|sorryAx|admit|axiom|constant|unsafe|native_decide|run_tac|run_elab|implemented_by|extern|macro|syntax|elab|initialize|builtin_initialize)\b|#(?:eval|reduce|check|print)\b")
    for row in manifest["written_sources"]:
        path = REPO / row["path"]
        assert not path.is_symlink()
        assert row["path"].startswith(SOURCE_ROOT + "/")
        raw = path.read_bytes()
        verify_identity(raw, row)
        assert len(raw) <= 524288
        code = without_comments(raw)
        assert not forbidden.search(code), "Forbidden code in " + row["path"]
        assert imports(raw) == row["imports"]
        assert re.findall(r"^set_option (.+)$", code, re.M) in (
            [], ["maxHeartbeats 0 in", "maxRecDepth 65536 in"])
        source_reviews.append({"path": row["path"], **identity(raw), "forbidden_code_hits": [],
                               "imports": imports(raw), "under_524288_bytes": True})

    for index, original in enumerate(claim["frozen_inputs"]):
        claim_bytes = from_git(CLAIM, original["path"])
        bank_bytes = from_git(BANK, original["path"])
        verify_identity(claim_bytes, original)
        assert claim_bytes == bank_bytes
        local_original = REPO.parent / "audit/group256-originals" / Path(original["path"]).name
        assert claim_bytes == local_original.read_bytes()
        ident = "intermediate" if index == 0 else "leaf" + str(index + 5).zfill(2)
        row = rows[ident]
        actual = (REPO / row["path"]).read_bytes()
        # Derive the sole amendment independently, without using builder offsets.
        start = claim_bytes.find(b"/-")
        assert start >= 0 and b"/-!" not in claim_bytes
        insert_at = start + 2
        assert actual[:insert_at] == claim_bytes[:insert_at]
        assert actual[insert_at:insert_at + 1] == b"!"
        assert actual[insert_at + 1:] == claim_bytes[insert_at:]
        original_code = without_comments(claim_bytes)
        assert without_comments(actual) == original_code[:insert_at] + " " + original_code[insert_at:]
        assert insert_at == row["insertion_offset"]
        expected_import = (QUADRANT if index == 0 else INTERMEDIATE).replace("OMA.", "OMAReductions.", 1)
        assert imports(actual) == [expected_import]
        original_reviews.append({"id": ident, "source_path": original["path"], **identity(claim_bytes),
                                 "matches_claim_and_bank_and_independent_original_copy": True,
                                 "only_change": {"inserted_byte": "!", "offset": insert_at},
                                 "original_proof_and_credit_bytes_preserved": True})

    intermediate = (REPO / rows["intermediate"]["path"]).read_bytes()
    ic = without_comments(intermediate)
    assert re.findall(r"^namespace (\S+)$", ic, re.M) == [INTERMEDIATE]
    assert re.findall(r"^end (\S+)$", ic, re.M) == [INTERMEDIATE]
    for index, (lo, hi) in enumerate(RANGES, 1):
        assert f"def H{index} : Prop := ∀ i : Nat, {lo} ≤ i → i < {hi} → RawRefuted i" in ic
    assert re.findall(r"^def (H[0-9]+) : Prop :=", ic, re.M) == ["H1", "H2", "H3", "H4"]
    signature = "theorem main : H1 → H2 → H3 → H4 → " + QUADRANT + ".H1 := by"
    assert signature in ic
    expected_reducer_tail = [signature, "intro h1 h2 h3 h4 i hlo hhi", "change RawRefuted i",
        "by_cases bound1 : i < 292", "· exact h1 i (by omega) bound1", "by_cases bound2 : i < 312",
        "· exact h2 i (by omega) bound2", "by_cases bound3 : i < 360",
        "· exact h3 i (by omega) bound3", "exact h4 i (by omega) hhi", "end " + INTERMEDIATE]
    ilines = syntax_lines(intermediate)
    assert ilines[ilines.index(signature):] == expected_reducer_tail

    wrapper_reviews = []
    for index, (number, bounds) in enumerate(zip(range(6, 10), RANGES), 1):
        name = str(number).zfill(2)
        original = (REPO / rows["leaf" + name]["path"]).read_bytes()
        wrapped = (REPO / rows["wrapper" + name]["path"]).read_bytes()
        namespace = "E107Group256Leaf" + name + "_8738"
        prefix = ("\nnamespace " + namespace + "\n").encode()
        suffix = ("\nend " + namespace + "\n").encode()
        assert wrapped.count(prefix) == 1 and wrapped.endswith(suffix)
        recovered = wrapped[:-len(suffix)].replace(prefix, b"", 1)
        assert recovered == original
        insertion = wrapped.index(prefix)
        assert original[:insertion].rstrip().endswith(b"-/")
        assert imports(original[:insertion]) == imports(original)
        assert not without_comments(original[:insertion]).splitlines()[1:] or all(
            not x.strip() for x in without_comments(original[:insertion]).splitlines()[1:])
        assert re.findall(r"^namespace (\S+)$", without_comments(wrapped), re.M) == [namespace]
        assert re.findall(r"^end (\S+)$", without_comments(wrapped), re.M) == [namespace]
        leaf_code = without_comments(original)
        assert not re.search(r"^\s*(?:namespace|end|section|open|export|variable)\b", leaf_code, re.M)
        target = INTERMEDIATE + ".H" + str(index)
        assert re.findall(r"^theorem (.*)$", leaf_code, re.M) == ["OMA.solution : " + target + " := by"]
        expected_indices = list(range(*bounds))
        table_indices = list(map(int, re.findall(r"^private def table([0-9]+) :", leaf_code, re.M)))
        start_indices = list(map(int, re.findall(r"\.trace_start ([0-9]+) ", leaf_code)))
        final_indices = list(map(int, re.findall(r"\.trace_finalize ([0-9]+) ", leaf_code)))
        bridge_indices = list(map(int, re.findall(r"\.refuted_iff_raw ([0-9]+) ", leaf_code)))
        alternatives = re.search(r"have alternatives : ([^\n]+) := by omega", leaf_code).group(1)
        alternative_indices = list(map(int, re.findall(r"i = ([0-9]+)", alternatives)))
        assert table_indices == start_indices == final_indices == bridge_indices == alternative_indices == expected_indices
        assert rows["wrapper" + name]["target"] == rows["leaf" + name]["target"] == target
        assert rows["wrapper" + name]["namespace"] == namespace
        assert rows["wrapper" + name]["theorem"] == namespace + ".OMA.solution"
        wrapper_reviews.append({"id": "wrapper" + name, "namespace": namespace,
                                "theorem": namespace + ".OMA.solution", "target": target,
                                "range": list(bounds), "case_count": len(expected_indices),
                                "namespace_insertion_after_import_and_credit_comment": insertion,
                                "exact_inverse_to_original_copy": True,
                                "tables_trace_starts_finalizers_bridges_and_alternatives_cover_exact_interval": True})

    closure = (REPO / rows["closure"]["path"]).read_bytes()
    expected_closure = ["import E107Group256ValidationLeaf" + str(n).zfill(2) + "_8738" for n in range(6, 10)]
    expected_closure += ["namespace E107Group256_8738", "theorem closed : " + QUADRANT + ".H1 :=", INTERMEDIATE + ".main"]
    expected_closure += ["E107Group256Leaf" + str(n).zfill(2) + "_8738.OMA.solution" for n in range(6, 10)]
    expected_closure += ["end E107Group256_8738"]
    assert syntax_lines(closure) == expected_closure
    assert rows["closure"]["target"] == QUADRANT + ".H1"
    assert rows["closure"]["theorem"] == "E107Group256_8738.closed"

    prerequisites = []
    for row in manifest["read_only_prerequisites"]:
        raw = from_git(CLAIM, row["path"])
        verify_identity(raw, row)
        local = REPO / row["path"]
        if local.exists():
            assert local.read_bytes() == raw
        if row["path"].endswith("Quadrant.lean"):
            code = without_comments(raw)
            assert "def H1 : Prop := ∀ i : Nat, 256 ≤ i → i < 366 → RawRefuted i" in code
            # The exact reconstruction data and RawRefuted body also match the parent.
            lo = raw.index(b"private def packedCopy")
            hi = raw.index(b"def H1 : Prop")
            i_lo = intermediate.index(b"private def packedCopy")
            i_hi = intermediate.index(b"def H1 : Prop")
            assert raw[lo:hi] == intermediate[i_lo:i_hi]
        prerequisites.append({"path": row["path"], **identity(raw), "read_only": True,
                              "matches_claim_git_object_and_local_copy_if_present": True})

    report = {
        "status": "SOURCE_REVIEW_PASS_LEAN_NOT_EXECUTED",
        "reviewer": "/root/audit_prs", "session_id": "sess-20261214-0409-8738",
        "reviewed_at_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "claim_commit": CLAIM, "original_bank_checkpoint": BANK,
        "source_manifest": identity(manifest_raw), "claim": identity(claim_raw),
        "review_script": identity(Path(__file__).read_bytes()),
        "originals": original_reviews, "sources": source_reviews, "wrappers": wrapper_reviews,
        "read_only_prerequisites": prerequisites,
        "reducer_contract": signature.removesuffix(" := by"),
        "unconditional_closure": "E107Group256_8738.closed : " + QUADRANT + ".H1",
        "all_four_original_premises_supplied_in_order": True,
        "original_parent_raw_reconstruction_data_and_predicate_byte_identical": True,
        "exact_interval": [256, 366], "case_count": 110,
        "largest_source_bytes": max(row["bytes"] for row in source_reviews),
        "source_manifest_and_claim_flags_accurately_withhold_lean_success": True,
        "anticipated_gate_counts": {"stock_stages": 7, "strict_compiler_fresh_kernel_pairs": 17,
                                    "literal_type_examples": 21, "named_axiom_reports": 37,
                                    "positioned_information_messages": 74, "wrapped_commands": 41},
        "lean_executed_by_this_review": False, "new_lean_acceptance_claimed": False,
        "root_problem_proved": False, "all_990_canonical_leaves_proved": False,
        "publication_performed": False,
        "limitations": ["This is byte authentication and source-contract review, not Lean elaboration or a kernel result.",
                        "The new Group256 stock and strict native/fresh-kernel gates remain required.",
                        "The closure only discharges the exact original [256,366) parent premise."]}
    destination = HERE / "review.json"
    destination.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({"status": report["status"], "report": str(destination.relative_to(REPO)),
                      "report_identity": identity(destination.read_bytes()),
                      "sources": len(source_reviews), "interval": report["exact_interval"],
                      "cases": report["case_count"], "largest_source_bytes": report["largest_source_bytes"]}, indent=2))


if __name__ == "__main__":
    main()
