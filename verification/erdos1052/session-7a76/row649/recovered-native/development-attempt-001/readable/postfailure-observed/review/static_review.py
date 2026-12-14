#!/usr/bin/env python3
"""Independent static review for the exact ordinary-mode row649 candidate."""
from collections import Counter
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "review"
GEN = ROOT / "lemmas/E1052Session7a76/Row649"


def require(value, message):
    if not value:
        raise RuntimeError(message)


def binding(path):
    data = path.read_bytes()
    return {"path": str(path.relative_to(ROOT)), "bytes": len(data),
            "sha256": hashlib.sha256(data).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()}


def normalized(text):
    return " ".join(text.split())


def statement(text, name):
    match = re.search(r"\btheorem\s+" + re.escape(name) + r"\s*:\s*(.*?)\s*:=", text, re.S)
    require(match is not None, "Unparameterized theorem missing: " + name)
    return normalized(match.group(1))


class LiteralCursor:
    """Parse the emitted Lean cursor independently of the emitter."""
    def __init__(self, text):
        tokens = []
        end = 0
        for match in re.finditer(r"\d+|some|none|[\[\](),⟨⟩]", text):
            require(not text[end:match.start()].strip(), "Unexpected cursor syntax")
            tokens.append(match.group())
            end = match.end()
        require(not text[end:].strip(), "Unexpected cursor suffix")
        self.tokens, self.index = tokens, 0

    def pop(self, expected=None):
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


original_path = ROOT / "original/CellOrdinary21997.lean"
original = original_path.read_text()
require(binding(original_path)["sha256"] == "400ddb81a4bda2ad95c4e615508edc40bb7fe6c9b63c8e5eafd41b5fb16c6a21", "Original source changed")
require(binding(original_path)["git_blob"] == "7d945d7f0b88ef7a276558bccc1ba0b7b3f07a19", "Original source blob differs")
remote = json.loads((OUT / "original-manifest-row649.json").read_text())
require(remote["manifest_git_blob"] == "495b38b277d8e9a0689fa1be8b8db3977455877b", "Wrong original manifest")
row = remote["row"]
require((remote["row_index"], row["mode"], row["base"], row["original_index"]) == (649, "ordinary", 21997, 734), "Wrong original row")
packed_hex = row["certificate"]
packed = int(packed_hex, 16)
require(re.findall(r"0x[0-9a-f]+", original) == [packed_hex, packed_hex], "Original literal differs from manifest")

contract_path = OUT / "Row649Contract.lean"
contract = contract_path.read_text()
root_input = json.loads((OUT / "independent-input-binding.json").read_text())
require(binding(contract_path)["sha256"] == root_input["contract"]["sha256"], "Root's independent contract changed")
require(root_input["row"] == row, "Independent manifest extractions differ")
require(re.findall(r"0x[0-9a-f]+", contract) == [packed_hex, packed_hex], "Contract literal differs")
final = (GEN / "Final.lean").read_text()
original_statements = {name: statement(original, name) for name in ["position", "accepted", "closed"]}
for name, expected in original_statements.items():
    require(statement(final, name) == expected, "Candidate signature changed: " + name)
    require(statement(contract, name + "_exact") == expected, "Contract signature changed: " + name)
    require(f"E1052Session7a76.Row649.{name}" in contract, "Contract RHS missing")

dependencies = {
    "PureNumericDefault.lean": "a79cd8ce002cbd6c952e536a0fa31ebb0be92ad586ae40a4ac2811f1bc4e3e1c",
    "lemmas/H3ResidualF2f3/Composition.lean": "ce3b02f31ab334518261f09366ea86b3ce5b3bce84240d26e186d4603868739b",
    "lemmas/H3SegmentedF2f3/Adapter.lean": "3b7b42499731c54f0c8129218c6cae99e75accc320ec052b31f1465f3d4cad4f",
}
for path, sha in dependencies.items():
    require(binding(ROOT / path)["sha256"] == sha, "Frozen dependency changed")
pure = (ROOT / "PureNumericDefault.lean").read_text()
rows_match = re.search(r"def ordinaryRows : List Nat := \[(.*?)\]", pure, re.S)
require(rows_match is not None, "Original ordinaryRows missing")
ordinary_rows = [int(value) for value in re.findall(r"\d+", rows_match.group(1))]
cell_names = re.search(r"(?m)^def ordinaryCells := (.*)$", pure).group(1).split(" ++ ")
require(cell_names == [f"ordinary{i}" for i in range(22)], "Ordinary cell concatenation changed")
ordinary_cells = []
for name in cell_names:
    match = re.search(r"def " + name + r" : List Nat := \[(.*?)\]", pure, re.S)
    require(match is not None, "Ordinary chunk missing")
    ordinary_cells.extend(int(value, 0) for value in re.findall(r"0x[0-9a-f]+|\d+", match.group(1)))
require(len(ordinary_rows) == len(ordinary_cells), "Ordinary table lengths differ")
require(ordinary_rows[734] == 21997 and ordinary_cells[734] == packed, "Original ordinary table index/literal mismatch")

word, multiplier, code, digits = packed >> 7, 1, 0, []
while word:
    consumed = 1 if word % 2 else 2
    digit = 8 if consumed == 1 else ((word // 2) % 2)
    digits.append(digit)
    code += digit * multiplier
    multiplier *= 9
    word //= 2 ** consumed
require(len(digits) == 637 and Counter(digits) == {0: 44, 1: 226, 8: 367}, "Unexpected original action stream")
require(packed % 128 == 55, "Unexpected cutoff exponent")
trace = json.loads((ROOT / "row649-cursors.json").read_text())
require((trace["row"], trace["w"], trace["e"], trace["mode"], trace["position"]) == (649, 21997, 53, "ordinary", 734), "Wrong trace parameters")
require(trace["packed"] == packed and trace["cutoff"] == 36028797018963968, "Wrong trace certificate/cutoff")
cursors = trace["cursors"]
require(len(cursors) == 21, "Wrong cursor count")
require(cursors[0] == [[[55, {"lower": 2048, "tags": [31, 223, 607], "ratio": [1, 1]}]], code], "Wrong initial cursor")
require(cursors[-1] == [[], 0], "Wrong terminal cursor")
for i, cursor in enumerate(cursors):
    require(cursor[1] == code // (9 ** min(32 * i, 637)), "Wrong residual code")
    require(i == 20 or bool(cursor[0]), "Premature empty frontier")
cursors_source = (GEN / "Cursors.lean").read_text()
blocks = re.findall(r"def cursor(\d\d) : Cursor :=\s*(.*?)(?=\n\ndef cursor|\n\ntheorem initial)", cursors_source, re.S)
require([name for name, _ in blocks] == [f"{i:02}" for i in range(21)], "Literal cursor definitions missing/reordered")
for i, (_, literal) in enumerate(blocks):
    require(LiteralCursor(literal).cursor() == cursors[i], "Full literal cursor differs from trace")

expected_residual = """def rowResidual (c : Cursor) : Option Nat :=
  residual WitegSingleExceptions.filter
    (WitegRawTerminals.valueAt (makeConfig 21997 53 .ordinary).tailCap
      (WitegDyadicFast.fastTable 21997 53 36028797018963968))
    (makeConfig 21997 53 .ordinary) c.1 c.2"""
require(normalized(expected_residual) in normalized(cursors_source), "Wrong original residual expression")
require(statement(cursors_source, "initial") == normalized(f"cursor00 = ([(55, some ⟨2048, [31, 223, 607], Fraction.one⟩)], WitegNumericInstructions.expand ({packed_hex} >>> 7))"), "Initial binding changed")
require(statement(cursors_source, "cutoff_exact") == f"2 ^ ({packed_hex} % 128) = 36028797018963968", "Cutoff theorem changed")
for i in range(20):
    source = (GEN / f"Segment{i:02}.lean").read_text()
    expected = f"checkSegment WitegSingleExceptions.filter 21997 53 .ordinary 36028797018963968 32 cursor{i:02} cursor{i+1:02} = true"
    require(statement(source, f"segment{i:02}") == expected, "Segment target changed")
    require(len(re.findall(r"(?m)^theorem\b", source)) == 1 and len(re.findall(r":=\s*by decide \+kernel", source)) == 1, "Unexpected segment proof")
links = re.findall(r"checkSegment_preserves_residual\s+WitegSingleExceptions\.filter\s+21997\s+53\s+\.ordinary\s+36028797018963968\s+32\s+cursor(\d\d)\s+cursor(\d\d)\s+segment(\d\d)", final)
require(links == [(f"{i:02}", f"{i+1:02}", f"{i:02}") for i in range(20)], "Incomplete residual chain")
require("_ = some 0 := rfl" in final and final.count("· decide +kernel") == 4, "Final endpoint/guard checks changed")
require(f"apply test_of_residual .ordinary 21997 {packed_hex}" in final, "Wrong packed acceptance bridge")
require("single _ _ _ accepted" in final, "Original search bridge changed")

generated = json.loads((ROOT / "row649-generated-manifest.json").read_text())
candidate_bindings = []
require(len(generated["files"]) == 22, "Wrong generated module count")
bad = re.compile(r"\b(sorry|admit|axiom|unsafe|native_decide|run_tac|elab|eval_expr|compile_inductive|extern|implemented_by)\b")
for item in generated["files"]:
    path = ROOT / item["path"]
    actual = binding(path)
    require(actual["sha256"] == item["sha256"], "Generated source manifest differs")
    require(bad.search(path.read_text()) is None, "Proof escape token detected")
    require("sixHoles" not in path.read_text() and "SixHoles" not in path.read_text(), "Wrong mode in candidate source")
    candidate_bindings.append(actual)
for name in ["GenerateRow649.lean", "generate_modules.py"]:
    require("sixHoles" not in (ROOT / name).read_text() and "SixHoles" not in (ROOT / name).read_text(), "Wrong mode in untrusted producer")
require(all(bad.search((ROOT / path).read_text()) is None for path in dependencies), "Proof escape in frozen dependency")
require(bad.search(contract) is None, "Proof escape in external contract")

report = {
    "kind": "INDEPENDENT_ROW649_STATIC_REVIEW", "session_id": "sess-20261214-0603-7a76",
    "reviewer": "/root/audit_swarm", "observed_utc": datetime.now(timezone.utc).isoformat(),
    "status": "PASSED_STATIC_REVIEW_KERNEL_GATES_PENDING",
    "claim_commit": "084e604b6df703548e387a6c533425f8db8548c4",
    "original_source_commit": "61fa3e91347285df3e135ed9ecc204f34b9a0f56",
    "scope": "Original manifest row649, ordinary mode, base21997, table index734; unchanged position/accepted/closed statements only.",
    "original_statements": original_statements,
    "ordinary_table_length": len(ordinary_rows), "ordinary_table_binding_passed": True,
    "all_mode_dependent_targets_are_ordinary": True,
    "packed_hex": packed_hex, "decoded_actions": len(digits), "histogram": dict(sorted(Counter(digits).items())),
    "cutoff_exponent": 55, "initial_depth": 55,
    "cursor_count": 21, "all_literal_cursor_fields_verified": True,
    "pending_counts": [len(cursor[0]) for cursor in cursors],
    "segment_fuels": [32] * 20, "actions_consumed": [32] * 19 + [29],
    "last_unused_fuel": 3, "complete_adjacent_residual_chain": True,
    "source_escape_tokens": [], "untrusted_generation_contributes_proof_axioms": False,
    "candidate_manifest": binding(ROOT / "row649-generated-manifest.json"),
    "candidate_sources": candidate_bindings,
    "frozen_dependencies": [binding(ROOT / path) for path in dependencies],
    "external_contract": binding(contract_path),
    "review_script": binding(Path(__file__)),
    "remaining_gates": ["Strict completion of the candidate build", "Fresh canonical strict compilation including independent contract", "Independent genuine kernel replay of each new module", "Exact named axiom audit"],
    "canonical_verdict": None, "whole_h3_verdict": None, "stock_checker_verdict": None, "upstream_publication": None,
}
(OUT / "static-review.json").write_text(json.dumps(report, indent=2) + "\n")
print(json.dumps({"status": report["status"], "candidate_manifest_sha256": report["candidate_manifest"]["sha256"],
                  "ordinary_table_length": len(ordinary_rows), "actions": len(digits), "sources": len(candidate_bindings),
                  "max_pending": max(report["pending_counts"]), "contract_sha256": report["external_contract"]["sha256"]}, indent=2))


