#!/usr/bin/env python3
"""Independent static review of the generated E107 canonical source packet.

Checks actual Lean text, graph edges, exact intervals, copied standard-type
predicates, every table/word literal, and every trace API application against
authenticated candidate data. It does not import the generator or run Lean.
"""
from __future__ import annotations

from collections import Counter
import hashlib
import json
from pathlib import Path
import re


HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
OUT = ROOT / "full-candidate"
MANIFEST_SHA = "e918804698ee0f23113afeccbf1171647097d1393b00fa038b36c234ba504a17"
ROOT_SHA = "d66558e71296fd77431bedc7f1b2b0fe530d6e45db8ff477762757181360444d"
ORIGINAL_SHA = "0b7a5bee434d46ccdf614e83a20e36f368a5b49abaf551540556b6de75570a39"
SIGNATURE_SHA = "3f5854385e43ebb84c26ed61e0f5d442c9bc3c77db717c18a25200750835fac0"
STEM = "Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H2.R2"
NS = "OMA.R_" + STEM.replace(".", "_")
MODULE = "OMAReductions.R_" + STEM.replace(".", "_")
CAP = 524288


def identity(data):
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()}


def norm(s):
    return re.sub(r"\s+", "", s)


def exactly(pattern, text, flags=0):
    xs = re.findall(pattern, text, flags)
    assert len(xs) == 1, (pattern, len(xs))
    return xs[0]


def check_identity(path, expected):
    data = path.read_bytes()
    actual = identity(data)
    assert all(actual[k] == expected[k] for k in actual), (path, actual, expected)
    return data.decode()


def main():
    manifest_bytes = (ROOT / "packet/full-packet-manifest.json").read_bytes()
    assert identity(manifest_bytes)["sha256"] == MANIFEST_SHA
    manifest = json.loads(manifest_bytes)
    assert manifest["status"] == "UNVERIFIED_LEAN_CANDIDATES"
    assert manifest["stock_checked"] is False and manifest["native_lean_checked"] is False
    assert manifest["root_problem_proved"] is False and manifest["maximum_submission_bytes"] == CAP
    originals = (ROOT / "interface/accepted-r2-original.lean").read_bytes()
    assert identity(originals)["sha256"] == ORIGINAL_SHA
    signature = (ROOT / "interface/public-signature.txt").read_bytes()
    assert identity(signature)["sha256"] == SIGNATURE_SHA
    signature_rhs = signature.decode().split("E107Copy91.Refuted i ↔", 1)[1]
    signature_rhs = re.sub(r"\bp\b", "packedCopy", signature_rhs)
    signature_rhs = re.sub(r"\bws\b", "validWordsCopy", signature_rhs)
    packed_original = exactly(r"^private def packed : Nat := (0x[0-9a-fA-F]+)$", originals.decode(), re.M)
    words_original = re.findall(r"^private def validWords : Array Nat := #\[(.*?)\]$", originals.decode(), re.M)
    assert len(words_original) == 2 and words_original[0] == words_original[1]
    prototype_path = next((ROOT / "child/reductions").glob("*.lean"))
    prototype = prototype_path.read_text()
    assert identity(prototype.encode())["sha256"] == "09271e20a35a25b673f43b5654db0f264a9dc360d642fdc267ef21eea5c2a143"
    raw = prototype[prototype.index("/- Exact untrusted reconstruction data"):prototype.index("\ndef H1 : Prop")]
    assert identity(raw.encode())["sha256"] == manifest["raw_predicate_sha256"]
    assert exactly(r"private def packedCopy : Nat := (0x[0-9a-fA-F]+)", raw) == packed_original
    assert exactly(r"private def validWordsCopy : Array Nat := #\[(.*?)\]", raw, re.S) == words_original[0]
    raw_rhs = raw.split("private def RawRefuted (i : Nat) : Prop :=", 1)[1]
    assert norm(raw_rhs) == norm(signature_rhs)
    inputs = []
    loaded = []
    for row in manifest["input_data"]:
        text = check_identity(ROOT / row["path"], row)
        inputs.append({"path": row["path"], **identity(text.encode())})
        loaded.append(json.loads(text))
    first, extra = loaded[0]["cases"], loaded[1]
    assert len({x["index"] for x in first}) == len(first) == 959
    assert len({x["index"] for x in extra}) == len(extra) == 34
    assert sorted({x["index"] for x in first} & {x["index"] for x in extra}) == [60, 63, 905]
    cases = {x["index"]: x for x in first}
    cases.update({x["index"]: x for x in extra})
    assert sorted(cases) == list(range(990))
    assert manifest["overlap_policy"] == {"indices": [60, 63, 905], "selected": "original Copy33 conversion"}
    rows = [manifest["root"]] + manifest["files"]
    assert len(rows) == 52 and len({r["path"] for r in rows}) == 52
    assert {str(p.relative_to(OUT)) for p in OUT.rglob("*.lean")} == {r["path"] for r in rows}
    source_text = {r["path"]: check_identity(OUT / r["path"], r) for r in rows}
    assert all(r["bytes"] < CAP for r in rows)
    root_text = source_text[manifest["root"]["path"]]
    assert identity(root_text.encode())["sha256"] == ROOT_SHA
    assert root_text == (ROOT / "interface/candidate" / manifest["root"]["path"]).read_text()
    assert root_text[root_text.index("\ndef H1 : Prop"):] == originals.decode()[originals.decode().index("\ndef H1 : Prop"):]
    root_ranges = [(0, 256), (256, 512), (512, 768), (768, 990)]
    obligations = {NS + f".H{j}": [a, b] for j, (a, b) in enumerate(root_ranges, 1)}
    providers = {}
    reduction_reviews = []
    leaf_reviews = []
    actual_leaf_indices = []
    actual_words = actual_chunks = actual_blocks = 0
    module_paths = {MODULE: manifest["root"]["path"]}
    for row in manifest["files"]:
        if row["kind"] == "reduction":
            module_paths[row["module"]] = row["path"]
    for row in manifest["files"]:
        path = row["path"]
        text = source_text[path]
        clean = re.sub(r"/-.*?-/", "", text, flags=re.S)
        assert not re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|run_tac|run_meta|initialize)\b", clean)
        assert not re.search(r"#(eval|check|print)\b", clean)
        imported = exactly(r"^import (\S+)$", text, re.M)
        assert imported == row["parent_module"] and imported in module_paths
        assert row["target"] not in providers
        providers[row["target"]] = row["path"]
        assert row["range"][0] < row["range"][1]
        assert "set_option maxHeartbeats 0 in\nset_option maxRecDepth 65536 in" in text
        stem = Path(path).stem
        namespace = "OMA.R_" + stem.replace(".", "_")
        if row["kind"] == "reduction":
            assert row["module"] == "OMAReductions.R_" + stem.replace(".", "_")
            assert exactly(r"^namespace (\S+)$", text, re.M) == namespace
            assert exactly(r"^end (\S+)$", text, re.M) == namespace
            copied = text[text.index("/- Exact untrusted reconstruction data"):text.index("\ndef H1 : Prop")]
            assert copied == raw
            hs = re.findall(r"^def H([1-4]) : Prop := ∀ i : Nat, ([0-9]+) ≤ i → i < ([0-9]+) → RawRefuted i$", text, re.M)
            assert 2 <= len(hs) <= 4 and [int(h[0]) for h in hs] == list(range(1, len(hs) + 1))
            ranges = [[int(a), int(b)] for _, a, b in hs]
            assert all(a < b for a, b in ranges)
            assert ranges[0][0] == row["range"][0] and ranges[-1][1] == row["range"][1]
            assert all(a[1] == b[0] for a, b in zip(ranges, ranges[1:]))
            for j, bounds in enumerate(ranges, 1):
                key = namespace + f".H{j}"
                assert key not in obligations
                obligations[key] = bounds
            main_type, body = exactly(r"theorem main : (.*?) := by\n(.*?)\nend " + re.escape(namespace), text, re.S)
            assert norm(main_type) == norm(" → ".join([f"H{j}" for j in range(1, len(hs)+1)] + [row["target"]]))
            assert len(re.findall(r"\b(?:theorem|lemma)\s", clean)) == 1
            top = imported == MODULE
            target_h = int(row["target"].rsplit(".H", 1)[1])
            intro = "  intro " + " ".join(f"h{j}" for j in range(1,len(hs)+1)) + " i "
            expected_lines = [intro + ("hhi" if top and target_h == 1 else "hlo hhi")]
            if top and target_h == 1:
                expected_lines.append("  have hlo : 0 ≤ i := Nat.zero_le i")
            if top:
                expected_lines.append(f"  apply ({NS}.refuted_iff_raw i packedCopy validWordsCopy (by rfl) (by rfl)).mpr")
            expected_lines.append("  change RawRefuted i")
            for j, (_, upper) in enumerate(ranges[:-1], 1):
                expected_lines.extend([f"  by_cases bound{j} : i < {upper}",
                                       f"  · exact h{j} i (by omega) bound{j}"])
            expected_lines.append(f"  exact h{len(hs)} i (by omega) hhi")
            assert norm(body) == norm("\n".join(expected_lines)), path
            reduction_reviews.append({"path": path, "target": row["target"], "range": row["range"],
                                      "children": [{"name": namespace + f".H{j}", "range": bounds}
                                                   for j, bounds in enumerate(ranges, 1)],
                                      "canonical_interface_direction": "mpr" if top else "definitional equality",
                                      "raw_predicate_exact_copy": True})
        else:
            assert row["kind"] == "proof" and row["module"] is None
            leaf_pin = exactly(r"^theorem OMA\.solution : (\S+) := by$", text, re.M)
            assert leaf_pin == row["target"]
            assert len(re.findall(r"\b(?:theorem|lemma)\s", clean)) == 1
            leaf_manifest = [x for x in manifest["leaves"] if x["path"] == path]
            assert len(leaf_manifest) == 1
            leaf_manifest = leaf_manifest[0]
            lo, hi = row["range"]
            indices = list(range(lo, hi))
            assert leaf_manifest["indices"] == indices
            assert leaf_manifest["sha256"] == row["sha256"]
            actual_leaf_indices.extend(indices)
            tables = re.findall(r"private def table([0-9]+) : Nat → Nat × Nat := fun j =>\n(.*?)\n(?=private def block)", text, re.S)
            assert [int(i) for i, _ in tables] == indices, path
            for i_str, table_body in tables:
                i = int(i_str)
                chunk_rows = re.findall(r"  if j = ([0-9]+) then \((0x[0-9a-fA-F]+), (0x[0-9a-fA-F]+)\) else\n", table_body)
                actual = [{"index": int(j), "offsets": off, "literals": lit} for j, off, lit in chunk_rows]
                assert actual == cases[i]["chunks"], (path, i)
                expected_body = "".join(f"  if j = {c['index']} then ({c['offsets']}, {c['literals']}) else\n" for c in actual) + "  (0, 0)\n"
                assert table_body == expected_body
                actual_chunks += len(actual)
            blocks = re.findall(r"private def block([0-9]+)_([0-9]+) : List Nat := \[(.*?)\]", text, re.S)
            expected_pairs = [(i, n) for i in indices for n in range(len(cases[i]["blocks"]))]
            assert [(int(i), int(n)) for i, n, _ in blocks] == expected_pairs
            for i_s, n_s, block_body in blocks:
                i, n = int(i_s), int(n_s)
                words = re.findall(r"0x[0-9a-fA-F]+", block_body)
                assert re.fullmatch(r"\s*(?:0x[0-9a-fA-F]+\s*,\s*)*0x[0-9a-fA-F]+\s*", block_body)
                assert words == cases[i]["blocks"][n], (path, i, n)
                actual_words += len(words)
                actual_blocks += 1
            proof = text.split("theorem OMA.solution :", 1)[1].split(":= by\n", 1)[1]
            assert proof.startswith("  intro i hlo hhi\n")
            proof = proof[len("  intro i hlo hhi\n"):]
            if len(indices) == 1:
                header = f"  have eq : i = {lo} := by omega\n  subst i\n"
                assert proof.startswith(header)
                proof = proof[len(header):]
                assert "rcases alternatives" not in proof
                single_case = True
            else:
                header = "  have alternatives : " + " ∨ ".join(f"i = {i}" for i in indices) + " := by omega\n"
                header += "  rcases alternatives with " + " | ".join("rfl" for _ in indices) + "\n"
                assert proof.startswith(header)
                proof = proof[len(header):]
                single_case = False
            lines = [line.strip().removeprefix("· ") for line in proof.splitlines() if line.strip()]
            cursor = 0
            final_ids = []
            for i in indices:
                expected_calls = [f"apply ({NS}.refuted_iff_raw {i} _ _ (by rfl) (by rfl)).mp",
                                  f"have t0 := {NS}.trace_start {i} table{i}"]
                k = 9552
                for n, block in enumerate(cases[i]["blocks"]):
                    expected_calls.append(f"have t{n+1} := {NS}.trace_extend {i} {k} table{i} block{i}_{n} t{n} (by decide +kernel)")
                    k += len(block)
                expected_calls.append(f"exact {NS}.trace_finalize {i} {k-1} table{i} t{len(cases[i]['blocks'])} (by decide +kernel)")
                assert lines[cursor:cursor+len(expected_calls)] == expected_calls, (path, i)
                cursor += len(expected_calls)
                final_ids.append(k - 1)
            assert cursor == len(lines)
            assert leaf_manifest["trace_words"] == sum(len(b) for i in indices for b in cases[i]["blocks"])
            leaf_reviews.append({"path": path, "target": row["target"], "range": row["range"],
                                 "case_count": len(indices), "single_case_tactic": single_case,
                                 "canonical_interface_direction": "mp", "predicted_and_word_literals_exact": True,
                                 "trace_words": leaf_manifest["trace_words"], "final_ids": final_ids})
    assert len(reduction_reviews) == 15 and len(leaf_reviews) == 36
    assert actual_leaf_indices == list(range(990))
    assert len(obligations) == len(providers) == 51 and set(obligations) == set(providers)
    file_rows = {x["path"]: x for x in manifest["files"]}
    for target, provider in providers.items():
        assert file_rows[provider]["range"] == obligations[target], (target, provider)
    for row in manifest["files"]:
        # Every edge removes a terminal .Hk(.Rn) path segment; no cycle or unrelated import.
        parent_stem = Path(module_paths[row["parent_module"]]).stem
        assert Path(row["path"]).stem.startswith(parent_stem + ".H")
    assert actual_words == manifest["diagnostic_word_count"] == 64335
    assert len(manifest["case_provenance"]) == 990
    for i, entry in enumerate(manifest["case_provenance"]):
        assert entry["index"] == i
        assert entry["provenance"] == cases[i]["provenance"] and entry["transformations"] == cases[i]["transformations"]
        assert entry["diagnostic"] == {"index": i, "checked_trace_words": sum(map(len, cases[i]["blocks"])),
                                        "final_empty_id": 9551 + sum(map(len, cases[i]["blocks"]))}
        assert i in next(x["indices"] for x in manifest["leaves"] if x["path"] == entry["leaf"])
    # Recheck all frozen bytes after the complete review.
    for row in rows:
        check_identity(OUT / row["path"], row)
    assert (ROOT / "packet/full-packet-manifest.json").read_bytes() == manifest_bytes
    report = {
        "schema": "e107-full-packet-independent-source-review-l8f5-v1",
        "session": "sess-20261211-2248-l8f5", "status": "STATIC_SOURCE_REVIEW_PASS",
        "native_lean_checked": False, "stock_checked": False,
        "registered_H2_proved": False, "root_problem_proved": False,
        "manifest": identity(manifest_bytes),
        "generator_read_only_review": identity((ROOT / "packet/generate_full_packet.py").read_bytes()),
        "auditor": identity(Path(__file__).read_bytes()), "input_data": inputs,
        "root": manifest["root"], "root_unchanged_from_frozen_interface": True,
        "root_H1_H4_main_tail_unchanged_from_accepted_R2": True,
        "raw_predicate": {"sha256": manifest["raw_predicate_sha256"],
                          "copies": 15, "private_data_literals_equal_canonical_root": True,
                          "body_equal_public_interface_RHS_modulo_named_data_and_whitespace": True},
        "counts": {"files": 52, "reductions_including_root": 16, "leaves": 36,
                   "cases": 990, "trace_words": actual_words, "blocks": actual_blocks,
                   "chunks": actual_chunks, "provided_obligations": len(providers),
                   "single_case_leaves": sum(x["single_case_tactic"] for x in leaf_reviews),
                   "total_source_bytes": sum(r["bytes"] for r in rows),
                   "maximum_source_bytes": max(r["bytes"] for r in rows)},
        "size_cap": {"bytes": CAP, "every_file_strictly_below_cap": True},
        "range_partition": {"root_quadrants": root_ranges, "covered_indices": [0, 990],
                            "each_index_appears_once": True, "every_H_has_exactly_one_provider": True},
        "overlap_policy": manifest["overlap_policy"], "reductions": reduction_reviews,
        "leaves": leaf_reviews,
        "remaining_gates": [
            "Actual Lean elaboration of public iff arguments through each private RawRefuted definition.",
            "Every decide +kernel equality, range tactic and reduction main must compile in the genuine canonical environment.",
            "Every compiled module needs independent kernel/axiom checks and the unchanged stock gate.",
            "Recursive upstream registration/acceptance is separate from this source-only review.",
        ],
    }
    (HERE / "source-review.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(json.dumps({"status": report["status"], **report["counts"]}, sort_keys=True))


if __name__ == "__main__":
    main()
