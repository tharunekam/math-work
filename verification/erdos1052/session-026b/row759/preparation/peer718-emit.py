#!/usr/bin/env python3
"""Emit exact row718 Lean obligations from untrusted full-cursor data.

Adapted from the released row607 emitter by sess-20261214-0603-7a76.
This program proves nothing.  The unchanged c9f42176 verifier must compile
every emitted source in a fresh project and independently replay every module.
No generator object is copied into the emitted source project.
"""

import argparse
import hashlib
import json
from pathlib import Path

SESSION = "sess-20261214-0410-df99"
CLAIM = "a2ea2ceeb20e9fa723ff287722237e1afbc03626"
ORIGINAL_COMMIT = "61fa3e91347285df3e135ed9ecc204f34b9a0f56"
PACKED = "0x4eaed6003add7583aeb6f51f55df576aefabebeba0fd5fbebf5efd5eae00c0007d575d7b68c000777f57dabb76d7daf5b6beff5beb60276800e37fd5d53b404f5bfeaea9fb5b680eeadbbaeac7d1b6b5f7dfeb7dfeff7faffffabeff5b7afed401daed6bed1d7db5baebd07a3e8faeffaeadd6ed1ff6eebead1b7b7bd7778f7fffab6debbef7f6ddedf7bead180eafb6ed6daeadd37"
NAMESPACE = "E1052SessionDf99.Row718"
MODULE = "lemmas.E1052SessionDf99.Row718"
ORIGINAL_NAMESPACE = "E1052H3Ced9.Remaining.Ordinary19961"
CONTRACT_MODULE = "review.Row718Contract"
CONTRACT_PIN = {"bytes":1780,"sha256":"cf65016917a376c201e91b7f556fe9b5cddbf99407bb80f7aaa4ce624aaadf84","git_blob":"23a5386342be470ffddca04cbd286e97f7ae633a"}
VERIFIER_SHA256 = "d682b25a76b18663b2508a4cb075140beb35c8e5d0fb87ce702e6252a02ed044"
BASE_TARGETS = ["H3ResidualF2f3.residual_singleton","H3ResidualF2f3.child_splice","H3ResidualF2f3.decode_succ","H3ResidualF2f3.advance_preserves_residual","H3ResidualF2f3.compose_segments","H3ResidualF2f3.decode_of_advance","H3ResidualF2f3.decode_of_segment_and_residual","H3ResidualF2f3.run_of_residual","H3ResidualF2f3.run_of_advance","H3ResidualF2f3.test_of_residual","H3ResidualF2f3.test_of_advance","H3SegmentedF2f3.cachedAdvance_eq","H3SegmentedF2f3.checkSegment_sound","H3SegmentedF2f3.checkSegment_preserves_residual"]
DEPENDENCIES = [
    {"input_name": "PureNumericDefault.lean", "module": "PureNumericDefault",
     "path": "PureNumericDefault.lean", "bytes": 350975,
     "sha256": "a79cd8ce002cbd6c952e536a0fa31ebb0be92ad586ae40a4ac2811f1bc4e3e1c",
     "git_blob": "900aa63f3c5c4f730f6bd0cf57e7bcab624fd965"},
    {"input_name": "Composition.lean", "module": "lemmas.H3ResidualF2f3.Composition",
     "path": "lemmas/H3ResidualF2f3/Composition.lean", "bytes": 10183,
     "sha256": "ce3b02f31ab334518261f09366ea86b3ce5b3bce84240d26e186d4603868739b",
     "git_blob": "99f5e92b51879b5abea45d88790fe29eb2442891"},
    {"input_name": "Adapter.lean", "module": "lemmas.H3SegmentedF2f3.Adapter",
     "path": "lemmas/H3SegmentedF2f3/Adapter.lean", "bytes": 3935,
     "sha256": "3b7b42499731c54f0c8129218c6cae99e75accc320ec052b31f1465f3d4cad4f",
     "git_blob": "e39ffdc48eb1df5529125e4c224eaedcd7fee6df"},
]
ORIGINAL_PIN = {
    "bytes": 1188,
    "sha256": "11c939e6e6846d173c580ecb13f8c334c44388121c85730ff5bf799a6939f2a6",
    "git_blob": "793d8d0294470c6fda8da6ce5c961cda84d351ca",
}
LIMITS = "set_option maxRecDepth 100000\nset_option maxHeartbeats 30000000\n"
CREDIT = """/-!
Exact original E1052 H3 packet row718, ordinary19961, table position645.
Session: sess-20261214-0410-df99.
Original search/certificate credits remain in PureNumericDefault.
Exact residual composition and cached adapter are by f2f3.
Full-cursor segmentation pattern is from released row607 by session7a76.
Generated data is untrusted; each full transition is proved by decide +kernel.
Only the original position/test/search-closure triple is in scope.
-/
"""


def require(condition, message):
    if not condition:
        raise ValueError(message)


def binding(data):
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode("ascii") + b"\0" + data).hexdigest()}


def read_regular(path):
    require(path.is_file() and not path.is_symlink(), "Missing or nonregular input: " + str(path))
    return path.read_bytes()


def pinned(path, expected):
    raw = read_regular(path)
    require(all(binding(raw)[key] == expected[key] for key in ("bytes", "sha256", "git_blob")),
            "Pinned input changed: " + str(path))
    return raw


def unique_object(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, "Duplicate JSON key: " + key)
        result[key] = value
    return result


def natural(n):
    require(type(n) is int and n >= 0 and n.bit_length() <= 8192, "Invalid or oversized natural literal")
    return str(n)


def state(s):
    require(type(s) is dict and set(s) == {"lower", "tags", "ratio"}, "Invalid full State fields")
    require(type(s["tags"]) is list and len(s["tags"]) <= 128, "Invalid or oversized tags")
    require(type(s["ratio"]) is list and len(s["ratio"]) == 2, "Invalid full Fraction fields")
    tags = ", ".join(map(natural, s["tags"]))
    ratio = ", ".join(map(natural, s["ratio"]))
    return f"⟨{natural(s['lower'])}, [{tags}], ⟨{ratio}⟩⟩"


def cursor(c):
    require(type(c) is list and len(c) == 2 and type(c[0]) is list, "Invalid full Cursor shape")
    require(len(c[0]) <= 256, "Oversized pending worklist")
    items = []
    for item in c[0]:
        require(type(item) is list and len(item) == 2, "Invalid pending item")
        depth, s = item
        value = "none" if s is None else "some " + state(s)
        items.append(f"({natural(depth)}, {value})")
    return "([" + ",\n    ".join(items) + "], " + natural(c[1]) + ")"


def expand(word):
    digits = []
    while word:
        if word & 1:
            digits.append(8)
            word >>= 1
        else:
            digits.append(1 if word & 2 else 0)
            word >>= 2
    result = 0
    for digit in reversed(digits):
        result = digit + 9 * result
    return result, digits


def json_bytes(value):
    return (json.dumps(value, indent=2, sort_keys=True) + "\n").encode("utf-8")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cursors", type=Path, required=True)
    parser.add_argument("--inputs", type=Path, required=True)
    parser.add_argument("--contract", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    raw = read_regular(args.cursors)
    require(len(raw) <= 8 * 1024 * 1024, "Cursor input exceeds 8 MiB")
    data = json.loads(raw, object_pairs_hook=unique_object)
    expected_keys = {"schema_version", "session_id", "row", "w", "e", "mode", "position",
                     "packed", "cutoff", "encoded_actions", "chunk_fuel", "max_segments",
                     "segments", "fully_terminated", "cursors"}
    require(type(data) is dict and set(data) == expected_keys, "Unexpected cursor input fields")
    fixed = {"schema_version": 1, "session_id": SESSION, "row": 718, "w": 19961, "e": 53,
             "mode": "ordinary", "position": 645, "packed": int(PACKED, 16),
             "cutoff": 36028797018963968, "encoded_actions": 830,
             "chunk_fuel": 32, "max_segments": 64}
    for key, expected in fixed.items():
        require(type(data[key]) is type(expected) and data[key] == expected, "Changed input field: " + key)
    require(data["fully_terminated"] is True, "Only an exact completed cursor chain may be emitted")
    n = data["segments"]
    require(type(n) is int and 1 <= n <= 64, "Invalid segment count")
    cursors = data["cursors"]
    require(type(cursors) is list and len(cursors) == n + 1, "Cursor/segment count mismatch")
    cutoff = 2 ** (int(PACKED, 16) % 128)
    code, digits = expand(int(PACKED, 16) >> 7)
    require(cutoff == data["cutoff"] and len(digits) == 830, "Original packed decoding changed")
    require(cursors[0] == [[[55, {"lower": 2048, "tags": [31, 223, 607], "ratio": [1, 1]}]], code],
            "Initial full cursor differs from the original")
    require(cursors[-1] == [[], 0], "Final full cursor is not exactly ([], 0)")
    rendered = []
    for i, c in enumerate(cursors):
        rendered.append(cursor(c))
        require(c[1] == code // (9 ** (32 * i)), "Wrong remaining instruction code")
        require(i == n or len(c[0]) > 0, "Premature empty pending worklist")
    input_root = args.inputs.resolve(strict=True)
    require(args.inputs.is_dir() and not args.inputs.is_symlink(), "Invalid input directory")
    dependencies = [(item, pinned(input_root / item["input_name"], item)) for item in DEPENDENCIES]
    original = pinned(input_root / "CellOrdinary19961.lean", ORIGINAL_PIN)
    contract = pinned(args.contract, CONTRACT_PIN)
    require(original.decode("utf-8").count(PACKED) == 2, "Original literal source changed")
    output = args.output
    require(not output.exists(), "Refusing to overwrite emitted source project")
    output.mkdir(parents=True)
    sources = []

    def write_raw(path, raw_bytes):
        target = output / path
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(raw_bytes)

    def write_module(module, content):
        raw_bytes = content.encode("utf-8") if isinstance(content, str) else content
        require(len(raw_bytes) <= 524288, "Emitted module exceeds fixed size limit")
        path = module.replace(".", "/") + ".lean"
        write_raw(path, raw_bytes)
        sources.append({"module": module, "path": path, **binding(raw_bytes)})

    for item, content in dependencies:
        write_module(item["module"], content)

    body = "import lemmas.H3SegmentedF2f3.Adapter\n\n" + CREDIT
    body += f"\nnamespace {NAMESPACE}\n\nopen WitegForest H3ResidualF2f3 H3SegmentedF2f3\n\n" + LIMITS + "\n"
    for i, literal in enumerate(rendered):
        body += f"def cursor{i:02} : Cursor :=\n  {literal}\n\n"
    body += f"theorem initial : cursor00 =\n    ([(55, some ⟨2048, [31, 223, 607], Fraction.one⟩)],\n      WitegNumericInstructions.expand ({PACKED} >>> 7)) := by decide +kernel\n\n"
    body += f"theorem cutoff_exact : 2 ^ ({PACKED} % 128) = {cutoff} := by decide +kernel\n\n"
    body += f"def rowResidual (c : Cursor) : Option Nat :=\n  residual WitegSingleExceptions.filter\n    (WitegRawTerminals.valueAt (makeConfig 19961 53 .ordinary).tailCap\n      (WitegDyadicFast.fastTable 19961 53 {cutoff}))\n    (makeConfig 19961 53 .ordinary) c.1 c.2\n\nend {NAMESPACE}\n"
    write_module(MODULE + ".Cursors", body)

    for i in range(n):
        body = f"import {MODULE}.Cursors\n\n" + CREDIT
        body += f"\nnamespace {NAMESPACE}\n\nopen H3SegmentedF2f3\n\n" + LIMITS + "\n"
        body += f"theorem segment{i:02} :\n    checkSegment WitegSingleExceptions.filter 19961 53 .ordinary\n      {cutoff} 32 cursor{i:02} cursor{i+1:02} = true := by decide +kernel\n\n"
        body += f"end {NAMESPACE}\n"
        write_module(MODULE + f".Segment{i:02}", body)

    body = "".join(f"import {MODULE}.Segment{i:02}\n" for i in range(n)) + "\n" + CREDIT
    body += f"\nnamespace {NAMESPACE}\n\nopen WitegForest WitegNumericInstructions WitegRejectedCover\nopen H3ResidualF2f3 H3SegmentedF2f3\n\n" + LIMITS + "\n"
    body += "theorem residual_closed : rowResidual cursor00 = some 0 := by\n  calc\n"
    for i in range(n):
        left = "rowResidual cursor00" if i == 0 else "_"
        body += f"    {left} = rowResidual cursor{i+1:02} :=\n      checkSegment_preserves_residual WitegSingleExceptions.filter 19961 53 .ordinary\n        {cutoff} 32 cursor{i:02} cursor{i+1:02} segment{i:02}\n"
    body += "    _ = some 0 := rfl\n\n"
    body += f"end {NAMESPACE}\n\nnamespace {ORIGINAL_NAMESPACE}\n\n"
    body += f"open WitegForest WitegNumericInstructions WitegRejectedCover\nopen H3ResidualF2f3 {NAMESPACE}\n\n" + LIMITS + "\n"
    body += f"theorem position : ordinaryRows[645]? = some 19961 ∧\n    ordinaryCells[645]? = some {PACKED} := by decide +kernel\n\n"
    body += f"theorem accepted : test .ordinary 19961 {PACKED} = true := by\n  apply test_of_residual .ordinary 19961 {PACKED}\n  · decide +kernel\n  · decide +kernel\n  · decide +kernel\n  · decide +kernel\n  · rw [cutoff_exact]\n    have h := residual_closed\n    rw [initial] at h\n    exact h\n\n"
    body += "theorem closed : (searchMode 19961 53 .ordinary).unresolved = 0 :=\n  single _ _ _ accepted\n\n"
    body += f"end {ORIGINAL_NAMESPACE}\n"
    write_module(MODULE + ".Final", body)
    write_module(CONTRACT_MODULE, contract)
    original_path = "original/CellOrdinary19961.lean"
    write_raw(original_path, original)
    targets = list(BASE_TARGETS) + [NAMESPACE + ".initial", NAMESPACE + ".cutoff_exact"]
    targets += [NAMESPACE + f".segment{i:02}" for i in range(n)]
    targets += [NAMESPACE + ".residual_closed"]
    targets += [ORIGINAL_NAMESPACE + "." + name for name in ("position", "accepted", "closed")]
    targets += [NAMESPACE + "Review." + name for name in ("position_exact", "accepted_exact", "closed_exact")]
    require(len(sources) == n + 6 and len(targets) == n + 23 and len(targets) == len(set(targets)),
            "Unexpected exact proof/audit inventory")
    manifest = {
        "schema_version": 1, "session_id": SESSION, "claim_commit": CLAIM,
        "source_commit": None, "original_source_commit": ORIGINAL_COMMIT,
        "scope": "h3_ordinary19961_row718_df99",
        "scope_description": "Original E1052 H3 packet row 718 only: ordinary-table index 645, base 19961, unchanged original position/accepted/closed theorem names and literal types. No whole-H3, stock-checker, publication, or merge verdict.",
        "sources": sources,
        "inputs": [{"path": original_path, **binding(original)}],
        "contract_module": CONTRACT_MODULE, "axiom_targets": targets,
    }
    manifest_raw = json_bytes(manifest)
    write_raw("source-manifest.json", manifest_raw)
    write_raw("source-manifest.sha256", (hashlib.sha256(manifest_raw).hexdigest() + "\n").encode("ascii"))
    provenance = {
        "schema_version": 1, "session_id": SESSION, "claim_commit": CLAIM,
        "status": "GENERATED_UNVERIFIED", "source_commit": None,
        "generated_sources_committed": False, "proof_accepted": False,
        "stock_checker_verdict": None, "upstream_publication": None,
        "input_data": binding(raw), "emitter": binding(Path(__file__).read_bytes()),
        "original_target": {"source_commit": ORIGINAL_COMMIT, "path": "lemmas/E1052H3Ced9/remaining/CellOrdinary19961.lean", **ORIGINAL_PIN},
        "contract": binding(contract), "verifier_sha256": VERIFIER_SHA256,
        "source_manifest": binding(manifest_raw),
        "encoded_actions": 830, "segment_fuel": 32, "segments": n,
        "full_cursor_fuel_capacity": 32 * n,
        "actual_actions": None,
        "action_note": "830 encoded digits are not the count of all actions. Implicit zero opcodes continue until the full cursor is ([],0); each segment theorem checks fuel32 including that tail.",
        "pending_counts": [len(c[0]) for c in cursors],
        "terminal_cursor": [[], 0], "candidate_modules": n + 2,
        "source_modules": n + 6, "expected_commands": 2 * n + 15,
        "named_axiom_reports": n + 23, "independent_literal_contracts": 3,
        "original_public_theorems": [ORIGINAL_NAMESPACE + "." + name for name in ("position", "accepted", "closed")],
        "sources": sources,
    }
    write_raw("generation-binding.json", json_bytes(provenance))
    print(json.dumps({"status": "GENERATED_UNVERIFIED", "source_commit": None,
                      "source_manifest_sha256": hashlib.sha256(manifest_raw).hexdigest(),
                      "segments": n, "source_modules": n + 6,
                      "expected_commands": 2 * n + 15, "named_axiom_reports": n + 23,
                      "proof_accepted": False}, sort_keys=True), flush=True)


if __name__ == "__main__":
    main()
