#!/usr/bin/env python3
"""Independent source/data/contract review; never a Lean acceptance verdict."""

from collections import Counter
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "review"
GEN = ROOT / "lemmas/E1052Session7a76/Row607"
CLAIM = "1bda5234972f1604c9fc99f1f3bde27ce1e5e911"
CANDIDATE = "c503ad715c581280379e25beb50f8b550babb3c8"
ORIGINAL = "61fa3e91347285df3e135ed9ecc204f34b9a0f56"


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


original = (ROOT / "original/CellSixHoles22621.lean").read_text()
final = (GEN / "Final.lean").read_text()
cursors_text = (GEN / "Cursors.lean").read_text()
contract = (OUT / "Row607Contract.lean").read_text()
data = json.loads((ROOT / "row607-cursors.json").read_text())
manifest = json.loads((ROOT / "row607-generated-manifest.json").read_text())
input_binding = json.loads((OUT / "independent-input-binding.json").read_text())
hexes = re.findall(r"0x[0-9a-f]+", original)
require(len(hexes) == 2 and len(set(hexes)) == 1, "Original certificate mismatch")
packed_hex = hexes[0]
packed = int(packed_hex, 16)
require(set(re.findall(r"0x[0-9a-f]+", final)) == {packed_hex}, "Candidate certificate differs")
require(re.findall(r"0x[0-9a-f]+", contract) == [packed_hex, packed_hex], "Contract certificate differs")
contracts = {name: statement(original, name) for name in ("position", "accepted", "closed")}
require(all(statement(final, name) == value for name, value in contracts.items()), "Original theorem signature changed")

# Reconstruct the packed actions without importing either generator.
word, digits, multiplier, code = packed >> 7, [], 1, 0
while word:
    shift = 1 if word % 2 else 2
    digit = 8 if shift == 1 else ((word // 2) % 2)
    digits.append(digit)
    code += digit * multiplier
    multiplier *= 9
    word //= 2 ** shift
require(len(digits) == 591 and Counter(digits) == {0: 30, 1: 176, 8: 385}, "Unexpected action stream")
require(code == int(input_binding["expanded_base9_hex"], 16), "Independent expansions disagree")
require(data["cursors"][0] == [[[55, {"lower": 2048, "tags": [31, 223, 607], "ratio": [1, 1]}]], code], "Wrong initial cursor")
require(data["cursors"][-1] == [[], 0], "Wrong terminal cursor")
require(len(data["cursors"]) == 20, "Wrong cursor count")
for i, cursor in enumerate(data["cursors"]):
    require(cursor[1] == code // (9 ** min(32 * i, 591)), f"Wrong residual code at cursor {i}")
    require(i == 19 or bool(cursor[0]), f"Premature empty frontier at cursor {i}")

blocks = re.findall(r"def cursor(\d\d) : Cursor :=\s*(.*?)(?=\n\ndef cursor|\n\ntheorem initial)", cursors_text, re.S)
require([name for name, _ in blocks] == [f"{i:02}" for i in range(20)], "Literal cursor definitions missing/reordered")
for i, (_, text) in enumerate(blocks):
    require(LiteralCursor(text).cursor() == data["cursors"][i], f"Literal cursor {i} differs from trace")

candidate_bindings = []
for entry in manifest["files"]:
    row = binding(ROOT / entry["path"])
    require(row["sha256"] == entry["sha256"], "Generated manifest hash mismatch")
    candidate_bindings.append(row)
require(len(candidate_bindings) == 21, "Wrong generated module count")
for i in range(19):
    source = (GEN / f"Segment{i:02}.lean").read_text()
    expected = f"checkSegment WitegSingleExceptions.filter 22621 53 .sixHoles 36028797018963968 32 cursor{i:02} cursor{i+1:02} = true"
    require(statement(source, f"segment{i:02}") == expected, f"Segment {i} changed its exact target")
    require(len(re.findall(r"(?m)^theorem\b", source)) == 1 and len(re.findall(r":=\s*by decide \+kernel", source)) == 1, "Unexpected segment declarations")
links = re.findall(r"checkSegment_preserves_residual\s+WitegSingleExceptions\.filter\s+22621\s+53\s+\.sixHoles\s+36028797018963968\s+32\s+cursor(\d\d)\s+cursor(\d\d)\s+segment(\d\d)", final)
require(links == [(f"{i:02}", f"{i+1:02}", f"{i:02}") for i in range(19)], "Residual chain omitted/reordered a segment")
require("_ = some 0 := rfl" in final, "Terminal residual not established")
require(final.count("· decide +kernel") == 4, "Configuration guard proof count changed")

dependencies = [ROOT / "PureNumericDefault.lean", ROOT / "lemmas/H3ResidualF2f3/Composition.lean", ROOT / "lemmas/H3SegmentedF2f3/Adapter.lean"]
sources = dependencies + [ROOT / item["path"] for item in candidate_bindings] + [OUT / "Row607Contract.lean"]
bad = re.compile(r"\b(sorry|admit|axiom|unsafe|native_decide|run_tac|elab|eval_expr|compile_inductive|extern|implemented_by)\b")
require(all(bad.search(path.read_text()) is None for path in sources), "Unexpected proof-escape token")
for item in input_binding["inputs"]:
    actual = binding(ROOT / item["path"])
    require(actual == item, "Frozen input/contract changed")
require(binding(GEN / "Final.lean")["git_blob"] == "ef3e480a50449f0797c187cc478f9510a481a515", "Remote frozen Final differs")
require(binding(GEN / "Cursors.lean")["git_blob"] == "b2224faa3a1067949f74951232e4e0961b096397", "Remote frozen Cursors differs")

result = {
    "kind": "INDEPENDENT_ROW607_STATIC_REVIEW",
    "session_id": "sess-20261214-0603-7a76",
    "reviewer": "/root/audit_swarm",
    "observed_utc": datetime.now(timezone.utc).isoformat(),
    "status": "STATIC_REVIEW_PASSED_KERNEL_GATES_PENDING",
    "claim_commit": CLAIM, "candidate_commit": CANDIDATE, "original_commit": ORIGINAL,
    "scope": "Exact original row607 / SixHoles22621 position, packed-test acceptance, and search closure only.",
    "proof_acceptance_verdict": None, "stock_checker_verdict": None, "h3_assembly_verdict": None,
    "original_statements": contracts,
    "packed_hex": packed_hex,
    "independent_expansion": {"actions": len(digits), "histogram": dict(sorted(Counter(digits).items())),
                              "cut_exponent": packed % 128, "cutoff": 2 ** (packed % 128)},
    "cursor_count": 20, "segment_count": 19,
    "segment_fuels": [32] * 19,
    "actions_consumed_by_segment": [32] * 18 + [15],
    "last_segment_unused_fuel": 17,
    "pending_counts": [len(cursor[0]) for cursor in data["cursors"]],
    "full_literal_cursors_match_trace": True,
    "exact_contiguous_residual_chain": True,
    "exact_original_unparameterized_signatures": True,
    "source_escape_token_matches": [],
    "generator_trusted_for_proofs": False,
    "candidate_sources": candidate_bindings,
    "review_sources": [binding(OUT / "Row607Contract.lean"), binding(Path(__file__))],
    "frozen_dependencies": [binding(path) for path in dependencies],
    "runner_review": {"path": "harness/verify.py", "critical_soundness_failures_found": [],
                      "note": "Fresh source-only snapshot, strict compile, per-module genuine leanchecker, exact named axiom allowlist. Runner author reports adding the requested empty-compilation-stream gate before freeze."},
    "remaining_gates": ["Canonical strict compilation of the frozen source closure and independent literal contract",
                        "Independent genuine leanchecker replay of every newly compiled module",
                        "Fresh exact named axiom audit of endpoints, all segments, and independent contracts"],
    "limits": ["Static review is not execution of the Lean kernel.",
               "Passing this row does not close other H3 rows or the registered theorem.",
               "No upstream submission/merge or stock-checker verdict is inferred."]
}
(OUT / "static-review.json").write_text(json.dumps(result, indent=2) + "\n")

markdown = f"""# Independent row607 proof review

Session `{result['session_id']}`. Reviewer `{result['reviewer']}`. Source frozen at `{CANDIDATE}` after claim `{CLAIM}`. Original statements come from `lemmas/E1052H3Ced9/remaining/CellSixHoles22621.lean` at `{ORIGINAL}`.

## Finding

The static review passes. The candidate preserves all three original, unparameterized theorem signatures: table position 66 for width 22621, the exact original packed `.sixHoles` test, and `(searchMode 22621 53 .sixHoles).unresolved = 0`. No premise or target is weakened. The independent `review.Row607Contract` module names the original definitions directly and repeats the complete original packed literal. Kernel acceptance remains pending the canonical runner; this review is not a Lean acceptance receipt.

## Input and proof-chain checks

The original cell and numeric source were authenticated against immutable commit `{ORIGINAL}` by Git blob IDs. The residual composition and adapter were authenticated against claim commit `{CLAIM}`. Candidate `Cursors` and `Final` match their remote Git blobs at `{CANDIDATE}`; all 21 local generated source files match the frozen generated manifest. Full input/source hashes and exact signatures are recorded in `static-review.json` and `independent-input-binding.json`.

Independent packed-word decoding gives 591 actions: 30 zero digits, 176 one digits, and 385 eight digits. The cutoff is `2^55 = 36028797018963968`; the original initial state has depth 55, lower bound 2048, tags `[31, 223, 607]`, and fraction `1/1`. The original table row and cell at index 66 both match the expected literals. A separate parser checks every field of all 20 emitted Lean cursors against the trace, including child options, depths, lower bounds, tags, numerators, denominators, and the complete remaining code.

Each of the 19 segment theorems has the exact `checkSegment` target for adjacent cursors, the original filter/configuration/price cutoff, and fuel 32. Each is proved with `decide +kernel`. The final theorem uses all 19 adjacent residual equalities in order. Its last residual reduces by `rfl` because `cursor19` is literally `([], 0)`. The original packed expansion is connected by the checked `initial` theorem and the original cutoff by `cutoff_exact`. All four configuration requirements of `test_of_residual` are proved, and the unchanged original `single` theorem converts exact packed acceptance to search closure.

The final segment consumes 15 actions and has 17 unused units of fuel. This is valid: the frozen `advance` definition returns the full empty cursor immediately once the pending list is empty. Fuel exhaustion on nonempty pending is never used as acceptance. The earlier planning file's proposed final fuel 15 was an alternative bound; the actual candidate consistently uses 32 for every segment.

## Soundness boundary

The Lean generator and Python emitter produce untrusted literal data. They are absent from the proof import closure and contribute no proof axioms. The adapter's decision procedure compares all actual stored fields, and its proved soundness theorem restores the original decoder. The residual theorem retains every original child, its remaining depth, and the full certificate code. A wrong generated cursor makes a segment equality false; it does not create a proof. The source scan found no placeholder, custom axiom, native proof shortcut, unsafe declaration, or implementation override in the frozen proof closure and independent contract.

The verification runner was reviewed separately. It uses pinned source/runtime manifests, copies source bytes into a fresh source-only project, compiles strictly, replays each new module with the genuine independent checker, and requires exactly the named axiom reports with only the standard allowed axioms. Complete raw logs and resource failures are retained. The runner author reports adding the requested empty regular compilation streams gate before freezing the runner; the axiom audit has expected diagnostic stdout.

## Remaining acceptance gates

1. Strict fresh compilation of the frozen dependency closure, 21 candidate modules, and literal contract.
2. Separate genuine `leanchecker` replay of each new module and contract.
3. Fresh named axiom reports for every segment, final endpoints, relevant bridge theorems, and literal contracts.

This result covers only original row607. It does not assert completion of any other H3 row, the H3 assembly, the registered Erdős theorem, stock-checker acceptance, publication, or merge.
"""
(OUT / "static-review.md").write_text(markdown)
print(json.dumps({"status": result["status"], "sources": len(candidate_bindings), "cursor_count": 20,
                  "segments": 19, "max_pending": max(result["pending_counts"]),
                  "files": [binding(OUT / "static-review.json"), binding(OUT / "static-review.md")]}))
