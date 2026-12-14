#!/usr/bin/env python3
"""Independent literal/data/source review for one frozen segmented H3 row.

This is a source review, not a Lean acceptance verdict.  It never imports the
generator and never edits any candidate source.  The same reviewed script is
usable in each row's review directory.
"""

from collections import Counter
from datetime import datetime, timezone
import argparse
import hashlib
import importlib.util
import json
from pathlib import Path
import re


ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "review"
EXPECTED_ORIGINAL_COMMIT = "61fa3e91347285df3e135ed9ecc204f34b9a0f56"
EXPECTED_CLAIM = "519eaa088665e27a823dc4f9ac9895ecec625d18"
EXPECTED_RUNNER_SHA = "d682b25a76b18663b2508a4cb075140beb35c8e5d0fb87ce702e6252a02ed044"
DEPENDENCIES = {
    "PureNumericDefault.lean": "a79cd8ce002cbd6c952e536a0fa31ebb0be92ad586ae40a4ac2811f1bc4e3e1c",
    "lemmas/H3ResidualF2f3/Composition.lean": "ce3b02f31ab334518261f09366ea86b3ce5b3bce84240d26e186d4603868739b",
    "lemmas/H3SegmentedF2f3/Adapter.lean": "3b7b42499731c54f0c8129218c6cae99e75accc320ec052b31f1465f3d4cad4f",
}
ORIGINAL_PINS = {
    643: (3253, 6, "0dc733f13d47d868b52e8c9a03e52dde9028f858c8309a35abd2d914f2755115", "5ed03a619d2196b0b11a187b59401fea982e50fd", 620, 60, {0: 45, 1: 223, 8: 352}),
    646: (6553, 20, "b9dcf67c62c93a2b03821bd0b69355979b8b1d55c25c7da9d7cd581d08f81333", "7f8ee95b8059327c48582565daaaabd33346e47a", 619, 56, {0: 55, 1: 223, 8: 341}),
}
CONTRACT_PINS = {
    643: "889d37e65feed72e1f363e6d15e0f196c58c5a85d05379fdcbe24d4b9f7cfcbb",
    646: "5b3032a6105417804110b131c6d6b1c019e014c6d1f1834f95b73cb8384493bf",
}


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def binding(path):
    data = path.read_bytes()
    return {"path": str(path.relative_to(ROOT)), "bytes": len(data),
            "sha256": hashlib.sha256(data).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()}


def normalized(text):
    return " ".join(text.split())


def statement(text, name):
    result = re.search(r"\btheorem\s+" + re.escape(name) + r"\s*:\s*(.*?)\s*:=", text, re.S)
    require(result is not None, "Missing unparameterized theorem: " + name)
    return normalized(result.group(1))


class LiteralCursor:
    """Parse literal Lean cursors independently of the Python/Lean emitters."""
    def __init__(self, text):
        tokens, end = [], 0
        for match in re.finditer(r"\d+|some|none|[\[\](),⟨⟩]", text):
            require(not text[end:match.start()].strip(), "Unexpected cursor syntax")
            tokens.append(match.group())
            end = match.end()
        require(not text[end:].strip(), "Unexpected cursor suffix")
        self.tokens, self.index = tokens, 0

    def pop(self, expected=None):
        require(self.index < len(self.tokens), "Incomplete cursor literal")
        result = self.tokens[self.index]
        self.index += 1
        require(expected is None or result == expected, f"Expected {expected}, got {result}")
        return result

    def natural(self):
        value = self.pop()
        require(value.isdigit(), "Non-natural cursor value")
        return int(value)

    def natlist(self):
        self.pop("[")
        items = []
        if self.tokens[self.index] != "]":
            items.append(self.natural())
            while self.tokens[self.index] == ",":
                self.pop(",")
                items.append(self.natural())
        self.pop("]")
        return items

    def item(self):
        self.pop("(")
        depth = self.natural()
        self.pop(",")
        option = self.pop()
        require(option in {"none", "some"}, "Invalid child option")
        state = None
        if option == "some":
            self.pop("⟨")
            lower = self.natural()
            self.pop(",")
            tags = self.natlist()
            self.pop(",")
            self.pop("⟨")
            numerator = self.natural()
            self.pop(",")
            denominator = self.natural()
            self.pop("⟩")
            self.pop("⟩")
            state = {"lower": lower, "tags": tags, "ratio": [numerator, denominator]}
        self.pop(")")
        return [depth, state]

    def cursor(self):
        self.pop("(")
        self.pop("[")
        pending = []
        if self.tokens[self.index] != "]":
            pending.append(self.item())
            while self.tokens[self.index] == ",":
                self.pop(",")
                pending.append(self.item())
        self.pop("]")
        self.pop(",")
        code = self.natural()
        self.pop(")")
        require(self.index == len(self.tokens), "Extra literal cursor content")
        return [pending, code]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--candidate-commit", default=None,
                        help="Optional immutable remote candidate commit; never inferred from local source bytes")
    args = parser.parse_args()
    require(args.candidate_commit is None or re.fullmatch(r"[0-9a-f]{40}", args.candidate_commit), "Invalid candidate commit")
    meta = json.loads((OUT / "original-input.json").read_text())
    row = meta["row"]
    index, width, table_index = row["index"], row["base"], row["original_index"]
    require(index in ORIGINAL_PINS and ROOT.name == f"row{index}", "Wrong row metadata")
    expected_width, expected_index, source_sha, source_blob, action_count, cut_exponent, histogram = ORIGINAL_PINS[index]
    require((width, table_index, row["mode"]) == (expected_width, expected_index, "sixHoles"), "Original row configuration changed")
    require(meta["original_source_commit"] == EXPECTED_ORIGINAL_COMMIT and meta["claim_commit"] == EXPECTED_CLAIM,
            "Original/claim commit metadata changed")
    prefix = f"lemmas/E1052Session7a76/Row{index}"
    gen = ROOT / prefix
    original_path = ROOT / ("original/" + row["module"] + ".lean")
    original_binding = binding(original_path)
    require(original_binding["sha256"] == source_sha and original_binding["git_blob"] == source_blob, "Original source changed")
    original = original_path.read_text()
    require(original == row["source"], "Metadata source differs from immutable original source")
    final = (gen / "Final.lean").read_text()
    cursors_text = (gen / "Cursors.lean").read_text()
    contract_path = OUT / f"Row{index}Contract.lean"
    contract = contract_path.read_text()
    require(binding(contract_path)["sha256"] == CONTRACT_PINS[index], "Independent literal contract changed")
    packed_hex = row["certificate"]
    packed = int(packed_hex, 16)
    require(re.findall(r"0x[0-9a-f]+", original) == [packed_hex, packed_hex], "Original certificate differs")
    require(set(re.findall(r"0x[0-9a-f]+", final)) == {packed_hex}, "Candidate packed certificate differs")
    require(re.findall(r"0x[0-9a-f]+", contract) == [packed_hex, packed_hex], "Contract certificate differs")
    original_types = {name: statement(original, name) for name in ("position", "accepted", "closed")}
    require(all(statement(final, name) == value for name, value in original_types.items()), "Original theorem signature changed")
    expected_contract_types = {
        "position_exact": f"WitegRejectedCover.sixHoleRows[{table_index}]? = some {width} ∧ WitegNumericInstructions.sixHolesCells[{table_index}]? = some {packed_hex}",
        "accepted_exact": f"WitegNumericInstructions.test WitegForest.Mode.sixHoles {width} {packed_hex} = true",
        "closed_exact": f"(WitegForest.searchMode {width} 53 WitegForest.Mode.sixHoles).unresolved = 0",
    }
    require(all(statement(contract, name) == value for name, value in expected_contract_types.items()), "Independent expected type changed or uses candidate alias")

    # The only dependency bytes admitted by this review are the original frozen closure.
    dep_bindings = [binding(ROOT / path) for path in DEPENDENCIES]
    require(all(item["sha256"] == DEPENDENCIES[item["path"]] for item in dep_bindings), "Frozen dependency changed")
    numeric = (ROOT / "PureNumericDefault.lean").read_text()
    def table(name, hexadecimal=False):
        found = re.search(r"def " + name + r"\s*:\s*List Nat\s*:=\s*\[(.*?)\]", numeric, re.S)
        require(found is not None, "Missing numeric source table: " + name)
        tokens = re.findall(r"0x[0-9a-f]+" if hexadecimal else r"\b\d+\b", found.group(1))
        return [int(value, 16 if hexadecimal else 10) for value in tokens]
    require(table("sixHoleRows")[table_index] == width, "Original width not at specified table index")
    require((table("sixHoles0", True) + table("sixHoles1", True))[table_index] == packed, "Original packed word not at specified table index")

    # Independent least-significant-bit decode of the unchanged expand definition.
    word, digits, multiplier, code = packed >> 7, [], 1, 0
    while word:
        shift = 1 if word % 2 else 2
        digit = 8 if shift == 1 else ((word // 2) % 2)
        digits.append(digit)
        code += digit * multiplier
        multiplier *= 9
        word //= 2 ** shift
    require(len(digits) == action_count and Counter(digits) == histogram, "Unexpected action stream")
    require(packed % 128 == cut_exponent, "Wrong certificate cutoff exponent")
    cutoff, fuel = 2 ** cut_exponent, 32
    segments = (action_count + fuel - 1) // fuel
    data = json.loads((ROOT / f"row{index}-cursors.json").read_text())
    require((data["row"], data["w"], data["e"], data["mode"], data["position"], data["packed"], data["cutoff"], data["actions"], data["chunk_fuel"])
            == (index, width, 53, "sixHoles", table_index, packed, cutoff, action_count, fuel), "Trace configuration differs")
    require(data["cursors"][0] == [[[55, {"lower": 2048, "tags": [31, 223, 607], "ratio": [1, 1]}]], code], "Wrong original initial cursor")
    require(data["cursors"][-1] == [[], 0] and len(data["cursors"]) == segments + 1, "Wrong terminal cursor or cursor count")
    for i, cursor in enumerate(data["cursors"]):
        require(cursor[1] == code // (9 ** min(fuel * i, action_count)), f"Wrong residual code at cursor {i}")
        require(i == segments or bool(cursor[0]), f"Premature empty frontier at cursor {i}")
    blocks = re.findall(r"def cursor(\d\d) : Cursor :=\s*(.*?)(?=\n\ndef cursor|\n\ntheorem initial)", cursors_text, re.S)
    require([name for name, _ in blocks] == [f"{i:02}" for i in range(segments + 1)], "Missing/reordered literal cursor definitions")
    for i, (_, text) in enumerate(blocks):
        require(LiteralCursor(text).cursor() == data["cursors"][i], f"Literal cursor {i} differs from trace")
    initial_type = f"cursor00 = ([(55, some ⟨2048, [31, 223, 607], Fraction.one⟩)], WitegNumericInstructions.expand ({packed_hex} >>> 7))"
    require(statement(cursors_text, "initial") == initial_type, "Initial bridge type changed")
    require(statement(cursors_text, "cutoff_exact") == f"2 ^ ({packed_hex} % 128) = {cutoff}", "Cutoff bridge changed")
    require(statement(final, "residual_closed") == "rowResidual cursor00 = some 0", "Residual endpoint changed")
    residual = re.search(r"def rowResidual \(c : Cursor\) : Option Nat :=\s*(.*?)\n\nend ", cursors_text, re.S)
    require(residual is not None, "Missing residual abbreviation")
    expected_residual = f"residual WitegSingleExceptions.filter (WitegRawTerminals.valueAt (makeConfig {width} 53 .sixHoles).tailCap (WitegDyadicFast.fastTable {width} 53 {cutoff})) (makeConfig {width} 53 .sixHoles) c.1 c.2"
    require(normalized(residual.group(1)) == expected_residual, "Residual abbreviation differs from original full decoder")

    require(index == 646, "This source review is specific to the row646 split17 repair")
    manifest_path = ROOT / "row646-split17-manifest.json"
    require(binding(manifest_path)["sha256"] == "de2b585b67753e4320eb093ef5da004bc6cc8e73d610480761209f0c04a4d456", "Split17 manifest changed")
    manifest = json.loads(manifest_path.read_text())
    expected_paths = [prefix + "/Cursors.lean"] + [prefix + f"/Segment{i:02}.lean" for i in range(17)]
    expected_paths += [prefix + "/" + name + ".lean" for name in ["Midpoint17", "Segment17A", "Segment17B", "Segment17", "Segment18", "Segment19", "Final"]]
    require([entry["path"] for entry in manifest["sources"]] == expected_paths, "Split17 manifest omits/reorders modules")
    candidate_bindings = [binding(ROOT / entry["path"]) for entry in manifest["sources"]]
    for actual, expected in zip(candidate_bindings, manifest["sources"]):
        require(all(actual[key] == expected[key] for key in actual), "Split17 source binding mismatch")
    old_manifest = json.loads((OUT / "initial-generated-manifest.json").read_text())
    for entry in old_manifest["files"]:
        if Path(entry["path"]).name not in {"Segment17.lean", "Final.lean"}:
            require(binding(ROOT / entry["path"])["sha256"] == entry["sha256"], "An original preserved cursor/segment source changed")
    midpoint_path = ROOT / "row646-midpoint17.json"
    require(binding(midpoint_path)["sha256"] == "4dad91f757ea30a083f2a55a0eea5638043b883f900f4c57487554ca840b69ef", "Midpoint trace changed")
    midpoint = json.loads(midpoint_path.read_text())
    require((midpoint["row"], midpoint["segment"], midpoint["fuel"]) == (646, 17, 16), "Wrong midpoint configuration")
    require(len(midpoint["cursor"][0]) == 16 and midpoint["cursor"][1] == code // (9 ** 560), "Wrong midpoint pending count/residual code")
    midpoint_source = (gen / "Midpoint17.lean").read_text()
    midpoint_match = re.search(r"def cursor17mid : Cursor :=\s*(.*?)\n\nend ", midpoint_source, re.S)
    require(midpoint_match is not None and LiteralCursor(midpoint_match.group(1)).cursor() == midpoint["cursor"], "Full literal midpoint differs from trace")
    require(manifest["fuel_plan"] == [32] * 17 + [16, 16, 32, 32], "Wrong repaired primitive fuel plan")
    require(manifest["actual_actions_consumed"] == [32] * 17 + [16, 16, 32, 11], "Wrong repaired action-consumption plan")
    for i in range(segments):
        if i == 17:
            continue
        source = (gen / f"Segment{i:02}.lean").read_text()
        expected = f"checkSegment WitegSingleExceptions.filter {width} 53 .sixHoles {cutoff} {fuel} cursor{i:02} cursor{i+1:02} = true"
        require(statement(source, f"segment{i:02}") == expected, f"Segment {i} changed its exact transition target")
        require(len(re.findall(r"(?m)^theorem\b", source)) == 1 and len(re.findall(r":=\s*by decide \+kernel", source)) == 1, "Unexpected segment declarations/proof")
    links = re.findall(r"checkSegment_preserves_residual\s+WitegSingleExceptions\.filter\s+" + str(width)
                       + r"\s+53\s+\.sixHoles\s+" + str(cutoff) + r"\s+32\s+cursor(\d\d)\s+cursor(\d\d)\s+segment(\d\d)", final)
    require(links == [(f"{i:02}", f"{i+1:02}", f"{i:02}") for i in range(segments) if i != 17], "Residual chain omits/reorders an unchanged segment")
    require(normalized(final).count("_ = rowResidual cursor18 := segment17") == 1, "Final does not use the repaired segment17 equality exactly once")
    for suffix, left, right in [("a", "cursor17", "cursor17mid"), ("b", "cursor17mid", "cursor18")]:
        source = (gen / ("Segment17" + suffix.upper() + ".lean")).read_text()
        expected = f"checkSegment WitegSingleExceptions.filter {width} 53 .sixHoles {cutoff} 16 {left} {right} = true"
        require(statement(source, "segment17" + suffix) == expected, "Split primitive target changed")
        require(len(re.findall(r"(?m)^theorem\b", source)) == 1 and len(re.findall(r":=\s*by decide \+kernel", source)) == 1, "Split primitive proof changed")
    composite = (gen / "Segment17.lean").read_text()
    require(statement(composite, "segment17") == "rowResidual cursor17 = rowResidual cursor18", "Composite segment17 type changed")
    split_links = re.findall(r"checkSegment_preserves_residual\s+WitegSingleExceptions\.filter\s+6553\s+53\s+\.sixHoles\s+72057594037927936\s+16\s+(cursor17mid|cursor17|cursor18)\s+(cursor17mid|cursor17|cursor18)\s+(segment17[ab])", composite)
    require(split_links == [("cursor17", "cursor17mid", "segment17a"), ("cursor17mid", "cursor18", "segment17b")], "Composite does not chain both exact 16-action proofs")
    require("_ = some 0 := rfl" in final and final.count("· decide +kernel") == 4, "Terminal residual/configuration guards changed")

    runner_path = ROOT / "harness/verify.py"
    require(binding(runner_path)["sha256"] == EXPECTED_RUNNER_SHA, "Reviewed runner changed")
    spec = importlib.util.spec_from_file_location("frozen_runner", runner_path)
    runner = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(runner)
    sources = list(DEPENDENCIES) + expected_paths + [f"review/Row{index}Contract.lean"]
    source_audits, available = [], set()
    for path in sources:
        module = path[:-5].replace("/", ".")
        source_audits.append(runner.source_audit((ROOT / path).read_bytes(), module, available))
        available.add(module)
    result = {
        "kind": f"INDEPENDENT_ROW{index}_STATIC_REVIEW", "status": "STATIC_REVIEW_PASSED_KERNEL_GATES_PENDING",
        "session_id": meta["session_id"], "reviewer": "/root/lean_setup", "observed_utc": datetime.now(timezone.utc).isoformat(),
        "claim_commit": EXPECTED_CLAIM, "candidate_commit": args.candidate_commit, "original_commit": EXPECTED_ORIGINAL_COMMIT,
        "scope": f"Original row {index}, six-hole table index {table_index}, width {width}: exact position/accepted/closed triple only.",
        "proof_acceptance_verdict": None, "stock_checker_verdict": None, "h3_assembly_verdict": None,
        "original_source": original_binding, "original_statements": original_types, "independent_contract_types": expected_contract_types,
        "packed_hex": packed_hex, "independent_expansion": {"actions": action_count, "histogram": histogram,
            "cut_exponent": cut_exponent, "cutoff": cutoff, "initial_depth": 55, "expanded_base9_hex": hex(code)},
        "cursor_count": segments + 2, "original_cursor_count": segments + 1,
        "segment_count": segments, "primitive_transition_count": segments + 1,
        "segment_fuels": [32] * 17 + [16, 16, 32, 32],
        "actions_consumed_by_segment": [32] * 17 + [16, 16, 32, 11],
        "additional_axiom_targets": ["E1052Session7a76.Row646.segment17a", "E1052Session7a76.Row646.segment17b"],
        "midpoint": {"prefix_actions": 560, "pending_count": 16, "full_literal_matches_trace": True,
                     "source": binding(gen / "Midpoint17.lean"), "trace": binding(midpoint_path)},
        "original_cursor_source_and_other_19_segments_unchanged": True,
        "repair_reason": "Development run001 Segment17 ended with external signal9; unknown cause, neither explicit timeout nor sampled RSS cap reached. Failed run remains preserved.",
        "last_segment_unused_fuel": segments * fuel - action_count,
        "pending_counts": [len(cursor[0]) for cursor in data["cursors"]],
        "full_literal_cursors_match_trace": True, "exact_contiguous_residual_chain": True,
        "exact_original_unparameterized_signatures": True, "generator_trusted_for_proofs": False,
        "candidate_sources": candidate_bindings, "frozen_dependencies": dep_bindings,
        "review_sources": [binding(contract_path), binding(Path(__file__))], "source_audits": source_audits,
        "runner_sha256": EXPECTED_RUNNER_SHA,
        "remaining_gates": ["Canonical strict source-only build", "Separate native replay of every module",
                            "Fresh exact named axiom allowlist audit", "Final unchanged source/runtime manifest checks"],
    }
    (OUT / "static-review.json").write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    text = f"""# Independent review of original row {index}

The static review passes for the exact original table position {table_index},
width {width}, packed test, and search closure. The candidate retains all
three original unparameterized theorem types. The independent contract
restates those types using original definitions and the full packed literal.
This source review is not a compiler, kernel, or stock-checker verdict.

The original source is pinned to `{EXPECTED_ORIGINAL_COMMIT}` by SHA-256 and
Git blob ID. Three unchanged dependencies are separately pinned. Every
candidate source matches the generated manifest. No candidate-defined alias
or hypothesis is used as the expected external theorem type.

Independent decoding gives {action_count} actions with histogram {histogram}.
The certificate cutoff is `2^{cut_exponent} = {cutoff}`. The initial search
depth remains 55, from the original exponent 53 plus two; it is not replaced
by the certificate cutoff exponent. Initial state fields are exactly lower
bound 2048, tags `[31, 223, 607]`, and fraction `1/1`.

All {segments + 1} original literal Lean cursors and the new full midpoint
were parsed independently and compared field by field with untrusted trace
data. The midpoint follows action 560, retains all 16 pending states, and
has exactly the unconsumed original base-nine certificate suffix. All original
cursor source bytes and the other 19 segment source bytes are unchanged.

Only original segment17 is replaced: two exact 16-action certificates prove
`cursor17 -> cursor17mid -> cursor18`, and a theorem composes their residual
equalities. The final assembly uses this composed equality at its original
position. Its other 19 links retain their exact 32-action targets. The proof
thus has 21 primitive transition checks and 20 coarse residual links, with
the unchanged original configuration, filter, and cutoff. The final chain
ends at the literal `([], 0)`. The last segment consumes
{action_count - fuel * (segments - 1)} actions and leaves
{segments * fuel - action_count} units of unused fuel after the pending list
is empty. The initial and cutoff bridges preserve the original packed input.
All four original configuration requirements remain explicit proofs.

The generator supplies data, not proofs. A changed cursor must satisfy the
later kernel-checked segment equality. Acceptance still requires the frozen
runner's strict clean build, all-module native replay, exact named recursive
axiom allowlist, and final source/runtime rechecks. No complete H3 result,
upstream publication, or merge is inferred.
"""
    (OUT / "static-review.md").write_text(text)
    print(json.dumps({"row": index, "status": result["status"], "sources": len(sources),
                      "coarse_segments": segments, "primitive_transitions": segments + 1,
                      "axiom_targets_expected": 25 + segments,
                      "max_pending": max(result["pending_counts"]), "report": str(OUT / "static-review.json")}))


if __name__ == "__main__":
    main()
