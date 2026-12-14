#!/usr/bin/env python3
"""Independent frozen Group512 source review. No Lean or Git mutation occurs."""
from pathlib import Path
import datetime
import hashlib
import json
import re
import subprocess

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[4]
EVIDENCE = HERE.parent
CLAIM = "9a3b705db20075c899e7fd09c14b8b2ff919282d"
ORIGINALS = "24be962169a4bca021bc76d4bea34939d75bedc7"
BANK = "b6e1c930043bbd5dbd883a7db46735e5ce6b2135"
EXPECTED_MANIFEST = "98f701161ef8dbe2634edef52c18f9c74afdf9b2efc7207a931ed11fac65348f"
EXPECTED_CLAIM = "36385327473a58d25f0453b27f419a4256c4523bddf52aa8d1eb02e3ed26f62e"
SOURCE_ROOT = "lemmas/E107Session8738/PacketGroups/Group512"
ROOT_NS = "OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R2"
QUADRANT = ROOT_NS + "_H3_R2"
INTERMEDIATE = QUADRANT + "_H1_R1"
RANGES = [(512, 604), (604, 612), (612, 622), (622, 657)]


def identity(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}


def git_bytes(ref, path):
    return subprocess.check_output(["git", "-C", str(REPO), "show", ref + ":" + path])


def verify_identity(raw, row):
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


def syntax_lines(raw):
    return [line.strip() for line in without_comments(raw).splitlines() if line.strip()]


def imports(raw):
    return re.findall(r"^import ([A-Za-z0-9_.]+)$", without_comments(raw), re.M)


def main():
    manifest_raw = (EVIDENCE / "source-manifest.json").read_bytes()
    claim_raw = (EVIDENCE / "claim.json").read_bytes()
    assert identity(manifest_raw)["sha256"] == EXPECTED_MANIFEST
    assert identity(claim_raw)["sha256"] == EXPECTED_CLAIM
    manifest, claim = json.loads(manifest_raw), json.loads(claim_raw)
    claim_path = str((EVIDENCE / "claim.json").relative_to(REPO))
    assert claim_raw == git_bytes(CLAIM, claim_path)
    assert manifest["claim_commit"] == CLAIM
    assert manifest["claim_sha256"] == EXPECTED_CLAIM
    assert manifest["original_source_commit"] == ORIGINALS
    assert manifest["original_bank_checkpoint"] == claim["original_bank_checkpoint"] == BANK
    assert claim["session_id"] == manifest["session_id"] == "sess-20261214-0409-8738"
    assert manifest["status"] == "PREPARED_PENDING_EXACT_STOCK_AND_NATIVE_CHECKS"
    for flag in ("new_lean_execution", "group_proved", "full_quadrant_proved", "all_990_proved", "publication_performed"):
        assert manifest[flag] is False and claim[flag] is False
    assert manifest["exact_interval"] == claim["exact_interval"] == [512, 657]
    assert manifest["conditional_quadrant_interval"] == claim["conditional_quadrant_interval"] == [512, 768]
    assert manifest["other_quadrant_premises_not_discharged"] == [[657, 716], [716, 768]]
    assert claim["unclaimed_other_quadrant_premises"] == [[657, 716], [716, 768]]
    assert claim["original_leaf_numbers"] == [19, 20, 21, 22]
    assert claim["original_leaf_intervals"] == [list(x) for x in RANGES]

    rows = {row["id"]: row for row in manifest["written_sources"]}
    expected_ids = {"quadrant", "intermediate", "closure"} | {
        kind + str(n) for n in range(19, 23) for kind in ("leaf", "wrapper")}
    assert len(manifest["written_sources"]) == 11 and set(rows) == expected_ids
    assert set(claim["owned_sources"]) == {
        str(Path(row["path"]).relative_to(SOURCE_ROOT)) for row in rows.values()}
    source_reviews, original_reviews, wrapper_reviews = [], [], []
    forbidden = re.compile(r"\b(?:sorry|sorryAx|admit|axiom|constant|unsafe|native_decide|run_tac|run_elab|implemented_by|extern|macro|syntax|elab|initialize|builtin_initialize)\b|#(?:eval|reduce|check|print)\b")
    source_bytes = {}
    for row in manifest["written_sources"]:
        path = REPO / row["path"]
        assert not path.is_symlink() and row["path"].startswith(SOURCE_ROOT + "/")
        raw = path.read_bytes()
        source_bytes[row["id"]] = raw
        verify_identity(raw, row)
        assert len(raw) <= 524288
        code = without_comments(raw)
        assert not forbidden.search(code), "Forbidden code in " + row["path"]
        assert imports(raw) == row["imports"]
        assert re.findall(r"^set_option (.+)$", code, re.M) in (
            [], ["maxHeartbeats 0 in", "maxRecDepth 65536 in"])
        source_reviews.append({"id": row["id"], "path": row["path"], **identity(raw),
                               "forbidden_code_hits": [], "imports": imports(raw),
                               "under_524288_bytes": True})

    assert len(claim["frozen_inputs"]) == 6
    assert {x["id"] for x in claim["frozen_inputs"]} == expected_ids - {"closure", "wrapper19", "wrapper20", "wrapper21", "wrapper22"}
    original_raws = {}
    for original in claim["frozen_inputs"]:
        ident = original["id"]
        original_raw = git_bytes(ORIGINALS, original["path"])
        verify_identity(original_raw, original)
        assert original["source_commit"] == ORIGINALS
        assert original_raw == git_bytes(BANK, original["path"]) == git_bytes(CLAIM, original["path"])
        original_raws[ident] = original_raw
        actual = source_bytes[ident]
        insertion = original_raw.index(b"/-") + 2
        assert b"/-!" not in original_raw
        assert actual == original_raw[:insertion] + b"!" + original_raw[insertion:]
        assert insertion == rows[ident]["insertion_offset"]
        assert rows[ident]["original_source_path"] == original["path"]
        expected_import = (ROOT_NS if ident == "quadrant" else QUADRANT if ident == "intermediate" else INTERMEDIATE).replace("OMA.", "OMAReductions.", 1)
        assert imports(actual) == [expected_import]
        original_reviews.append({"id": ident, "path": original["path"], **identity(original_raw),
                                 "matches_original_claim_and_bank_git_objects": True,
                                 "only_change": {"inserted_byte": "!", "offset": insertion},
                                 "exact_byte_inverse": True, "original_proof_data_and_credit_preserved": True})

    reducer_reviews = []
    for ident, namespace, ranges, parent_target in (
        ("quadrant", QUADRANT, [(512, 657), (657, 716), (716, 768)], ROOT_NS + ".H3"),
        ("intermediate", INTERMEDIATE, RANGES, QUADRANT + ".H1")):
        raw = source_bytes[ident]
        code = without_comments(raw)
        assert re.findall(r"^namespace (\S+)$", code, re.M) == [namespace]
        assert re.findall(r"^end (\S+)$", code, re.M) == [namespace]
        hypotheses = ["H" + str(i) for i in range(1, len(ranges) + 1)]
        assert re.findall(r"^def (H[0-9]+) : Prop :=", code, re.M) == hypotheses
        for i, (lo, hi) in enumerate(ranges, 1):
            assert f"def H{i} : Prop := ∀ i : Nat, {lo} ≤ i → i < {hi} → RawRefuted i" in code
        signature = "theorem main : " + " → ".join(hypotheses + [parent_target]) + " := by"
        tail = [signature, "intro " + " ".join(h.lower() for h in hypotheses) + " i hlo hhi"]
        if ident == "quadrant":
            tail.append("apply (" + ROOT_NS + ".refuted_iff_raw i packedCopy validWordsCopy (by rfl) (by rfl)).mpr")
        tail.append("change RawRefuted i")
        for i, (_, bound) in enumerate(ranges[:-1], 1):
            tail.extend([f"by_cases bound{i} : i < {bound}", f"· exact h{i} i (by omega) bound{i}"])
        tail.extend([f"exact h{len(ranges)} i (by omega) hhi", "end " + namespace])
        lines = syntax_lines(raw)
        assert lines[lines.index(signature):] == tail
        assert rows[ident]["hypothesis_count"] == len(ranges)
        assert rows[ident]["target"] == parent_target
        assert rows[ident]["theorem"] == namespace + ".main"
        assert rows[ident]["literal_type"] == " → ".join([namespace + "." + h for h in hypotheses] + [parent_target])
        reducer_reviews.append({"id": ident, "namespace": namespace, "hypothesis_count": len(ranges),
                                "ranges": [list(x) for x in ranges], "signature": signature.removesuffix(" := by"),
                                "original_case_split_and_proof_tail_byte_authenticated": True})
    reconstruction = lambda raw: raw[raw.index(b"private def packedCopy"):raw.index(b"def H1 : Prop")]
    assert reconstruction(source_bytes["quadrant"]) == reconstruction(source_bytes["intermediate"])

    all_cases = []
    for i, (number, bounds) in enumerate(zip(range(19, 23), RANGES), 1):
        ident = str(number)
        original, wrapped = source_bytes["leaf" + ident], source_bytes["wrapper" + ident]
        namespace = "E107Group512Leaf" + ident + "_8738"
        prefix = ("\nnamespace " + namespace + "\n").encode()
        suffix = ("\nend " + namespace + "\n").encode()
        assert wrapped.count(prefix) == 1 and wrapped.endswith(suffix)
        assert wrapped[:-len(suffix)].replace(prefix, b"", 1) == original
        insertion = wrapped.index(prefix)
        assert original[:insertion].rstrip().endswith(b"-/")
        assert imports(original[:insertion]) == imports(original)
        assert syntax_lines(original[:insertion]) == ["import " + imports(original)[0]]
        wc, lc = without_comments(wrapped), without_comments(original)
        assert re.findall(r"^namespace (\S+)$", wc, re.M) == [namespace]
        assert re.findall(r"^end (\S+)$", wc, re.M) == [namespace]
        assert not re.search(r"^\s*(?:namespace|end|section|open|export|variable)\b", lc, re.M)
        target = INTERMEDIATE + ".H" + str(i)
        assert re.findall(r"^theorem (.*)$", lc, re.M) == ["OMA.solution : " + target + " := by"]
        expected = list(range(*bounds))
        tables = list(map(int, re.findall(r"^private def table([0-9]+) :", lc, re.M)))
        starts = list(map(int, re.findall(r"\.trace_start ([0-9]+) ", lc)))
        finishes = list(map(int, re.findall(r"\.trace_finalize ([0-9]+) ", lc)))
        bridges = list(map(int, re.findall(r"\.refuted_iff_raw ([0-9]+) ", lc)))
        alternatives = re.search(r"have alternatives : ([^\n]+) := by omega", lc).group(1)
        choices = list(map(int, re.findall(r"i = ([0-9]+)", alternatives)))
        assert tables == starts == finishes == bridges == choices == expected
        all_cases.extend(expected)
        assert rows["wrapper" + ident]["target"] == rows["leaf" + ident]["target"] == target
        assert rows["wrapper" + ident]["namespace"] == namespace
        assert rows["wrapper" + ident]["theorem"] == namespace + ".OMA.solution"
        assert rows["wrapper" + ident]["hypothesis_count"] == rows["leaf" + ident]["hypothesis_count"] == 0
        wrapper_reviews.append({"id": "wrapper" + ident, "namespace": namespace,
                                "theorem": namespace + ".OMA.solution", "target": target,
                                "range": list(bounds), "case_count": len(expected),
                                "namespace_insertion_after_import_and_credit_comment": insertion,
                                "exact_inverse_to_original_copy": True,
                                "tables_trace_starts_finalizers_bridges_and_alternatives_cover_exact_interval": True})
    assert all_cases == list(range(512, 657)) and len(all_cases) == 145

    closure = source_bytes["closure"]
    expected_closure = ["import E107Group512ValidationLeaf" + str(n) + "_8738" for n in range(19, 23)]
    expected_closure += ["namespace E107Group512_8738", "theorem closed : " + QUADRANT + ".H1 :=", INTERMEDIATE + ".main"]
    expected_closure += ["E107Group512Leaf" + str(n) + "_8738.OMA.solution" for n in range(19, 23)]
    expected_closure += ["end E107Group512_8738"]
    assert syntax_lines(closure) == expected_closure
    assert rows["closure"]["target"] == rows["closure"]["literal_type"] == QUADRANT + ".H1"
    assert rows["closure"]["theorem"] == "E107Group512_8738.closed"
    assert rows["closure"]["hypothesis_count"] == 0

    prerequisites = []
    assert len(manifest["read_only_prerequisites"]) == 1
    for row in manifest["read_only_prerequisites"]:
        raw = git_bytes(row["source_commit"], row["path"])
        verify_identity(raw, row)
        assert (REPO / row["path"]).read_bytes() == raw
        assert row["source_commit"] == "ae6d33ac2615c421cf86405e6ba7f2945247c779"
        assert row["sha256"] == "e1ad997a5e1c281e0af7dec198350da35de60b5804e46e5f74320f94f5e0a1f2"
        peer_review = REPO / "verification/e107-reduced-9538/session-8738/group256/source-review/peer-root/review.json"
        assert identity(peer_review.read_bytes())["sha256"] == "f4174a7af246056c6967f0f0002b90b4946bc3e7241475056efd74cb1e48741c"
        code = without_comments(raw)
        assert "def H3 : Prop := ∀ i : Nat, 512 ≤ i → i < 768 →" in code
        prerequisites.append({"path": row["path"], **identity(raw), "source_commit": row["source_commit"],
                              "read_only": True, "matches_peer_git_object_and_previously_reviewed_local_bytes": True})

    report = {
        "status": "SOURCE_REVIEW_PASS_LEAN_NOT_EXECUTED", "reviewer": "/root/audit_prs",
        "session_id": "sess-20261214-0409-8738",
        "reviewed_at_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "claim_commit": CLAIM, "original_source_commit": ORIGINALS, "original_bank_checkpoint": BANK,
        "source_manifest": identity(manifest_raw), "claim": identity(claim_raw),
        "review_script": identity(Path(__file__).read_bytes()),
        "originals": original_reviews, "sources": source_reviews, "reducers": reducer_reviews,
        "wrappers": wrapper_reviews, "read_only_prerequisites": prerequisites,
        "unconditional_closure": "E107Group512_8738.closed : " + QUADRANT + ".H1",
        "all_four_original_premises_supplied_in_order": True,
        "reconstruction_data_and_raw_predicate_byte_identical_across_owned_reducers": True,
        "exact_interval": [512, 657], "case_count": 145,
        "conditional_quadrant_interval": [512, 768],
        "other_quadrant_premises_not_discharged": [[657, 716], [716, 768]],
        "largest_source_bytes": max(x["bytes"] for x in source_reviews),
        "source_manifest_and_claim_flags_accurately_withhold_lean_success": True,
        "anticipated_gate_counts": {"stock_stages": 7, "strict_compiler_fresh_kernel_pairs": 17,
                                    "literal_type_examples": 21, "named_axiom_reports": 37,
                                    "positioned_information_messages": 74, "wrapped_commands": 41},
        "stock_hypothesis_counts": [4, 3, 4, 0, 0, 0, 0],
        "lean_executed_by_this_review": False, "new_lean_acceptance_claimed": False,
        "full_third_quadrant_proved": False, "root_problem_proved": False,
        "all_990_canonical_leaves_proved": False, "publication_performed": False,
        "limitations": ["This is byte authentication and source-contract review, not Lean elaboration or a kernel result.",
                        "The shared Root and the exact seven stages still require the unchanged stock gate and fresh native compiler/kernel validation.",
                        "Only [512,657) is claimed for unconditional closure; [657,716) and [716,768) remain separate obligations."]}
    target = HERE / "review.json"
    target.write_text(json.dumps(report, indent=2, ensure_ascii=False) + "\n")
    print(json.dumps({"status": report["status"], "report": str(target.relative_to(REPO)),
                      **identity(target.read_bytes()), "sources": len(source_reviews),
                      "cases": 145, "largest_source_bytes": report["largest_source_bytes"]}))


if __name__ == "__main__":
    main()
