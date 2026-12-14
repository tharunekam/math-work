#!/usr/bin/env python3
"""Emit full-cursor kernel obligations for exact original H3 row678.

Adapted from the accepted row607 emitter by session7a76. The input is
untrusted witness data. Generated Lean sources become proof evidence only
after their committed bytes pass the independent strict compiler/kernel gate.
"""

import argparse
import hashlib
import json
from pathlib import Path

SESSION = "sess-20261214-0558-9464"
PACKED_HEX = "0x1dae03eb1d75ba03bd7df6a13ad75ed1d75f5bdbebabed75bdf5d5bafeab18e3aeada75dfbdbdef5ffff501baf77eb751d77ef7add7bd6d6fef68000ffa8edadf575d776bebbebebaf5689cff5d4060fb5d6ded5ebab6ffabebdf5a00f76bbdaf7aeae8eb68dff7fffaf5776fbedebbbddef7d5ff6a3ae8ed7db6bef56ed39"
PACKED = int(PACKED_HEX, 16)
WIDTH = 3593
EXPONENT = 53
POSITION = 8
FUEL = 32
MAX_SEGMENTS = 256
NAMESPACE = "E1052Session9464.Row678.Segmented"
MODULE = NAMESPACE
MODULE_DIR = Path("E1052Session9464/Row678/Segmented")
ORIGINAL_COMMIT = "61fa3e91347285df3e135ed9ecc204f34b9a0f56"
ORIGINAL_PATH = "lemmas/E1052H3Ced9/remaining/CellSixHoles3593.lean"
ORIGINAL_BLOB = "6f255f683d95645682a26cf9116f99aa8c64be20"
ORIGINAL_SHA256 = "245bebf116354bab944f892410bde4035348f3a64ec634d3040e39cb0e9e8dde"

CREDIT = """/-!
Exact original H3 row678: sixHoles3593, original table position8.
Session: sess-20261214-0558-9464.
Original verifier and certificates retain their inherited authorship.
Residual composition and cached adapter: f2f3.
Full-cursor generator/emitter template: session7a76's accepted row607.
Witness data is untrusted; every transition requires decide +kernel.
-/"""
LIMITS = "set_option maxRecDepth 100000\nset_option maxHeartbeats 30000000"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def natural(value):
    require(type(value) is int and value >= 0, "Expected a natural number")
    return str(value)


def check_state(value):
    require(type(value) is dict and set(value) == {"lower", "tags", "ratio"},
            "Malformed state")
    natural(value["lower"])
    require(type(value["tags"]) is list, "Malformed tags")
    for tag in value["tags"]:
        natural(tag)
    require(type(value["ratio"]) is list and len(value["ratio"]) == 2,
            "Malformed ratio")
    for number in value["ratio"]:
        natural(number)


def check_cursor(value):
    require(type(value) is list and len(value) == 2, "Malformed cursor")
    require(type(value[0]) is list, "Malformed pending work")
    natural(value[1])
    for item in value[0]:
        require(type(item) is list and len(item) == 2, "Malformed pending item")
        natural(item[0])
        if item[1] is not None:
            check_state(item[1])


def state_literal(value):
    tags = ", ".join(natural(x) for x in value["tags"])
    numerator, denominator = value["ratio"]
    return ("⟨" + natural(value["lower"]) + ", [" + tags + "], ⟨" +
            natural(numerator) + ", " + natural(denominator) + "⟩⟩")


def cursor_literal(value):
    pending = []
    for depth, state in value[0]:
        term = "none" if state is None else "some " + state_literal(state)
        pending.append("(" + natural(depth) + ", " + term + ")")
    return "([" + ",\n    ".join(pending) + "], " + natural(value[1]) + ")"


def expand(word):
    digits = []
    while word:
        if word & 1:
            digits.append(8)
            word >>= 1
        else:
            digits.append(1 if word & 2 else 0)
            word >>= 2
    code = 0
    for digit in reversed(digits):
        code = digit + 9 * code
    return code, digits


def digest_record(path, content, module):
    blob_header = b"blob " + str(len(content)).encode("ascii") + b"\0"
    return {
        "path": path.as_posix(),
        "module": module,
        "bytes": len(content),
        "sha256": hashlib.sha256(content).hexdigest(),
        "git_blob": hashlib.sha1(blob_header + content).hexdigest(),
    }


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--input", type=Path, required=True)
    parser.add_argument("--output-root", type=Path, required=True)
    parser.add_argument("--manifest", type=Path, required=True)
    args = parser.parse_args()
    raw = args.input.read_bytes()
    data = json.loads(raw)
    expected_keys = {
        "session_id", "row", "w", "e", "mode", "position", "packed",
        "cutoff", "encoded_digits", "chunk_fuel", "max_segments",
        "segments", "cursors",
    }
    require(type(data) is dict and set(data) == expected_keys,
            "Unexpected generator schema")
    require(data["session_id"] == SESSION, "Wrong session")
    for key in ["row", "w", "e", "position", "packed", "cutoff",
                "encoded_digits", "chunk_fuel", "max_segments", "segments"]:
        natural(data[key])
    require((data["row"], data["w"], data["e"], data["mode"], data["position"])
            == (678, WIDTH, EXPONENT, "sixHoles", POSITION), "Wrong row")
    require(data["packed"] == PACKED, "Wrong original certificate")
    cutoff = 2 ** (PACKED % 128)
    require(data["cutoff"] == cutoff, "Wrong cutoff")
    require(data["chunk_fuel"] == FUEL, "Wrong segment fuel")
    require(data["max_segments"] == MAX_SEGMENTS, "Wrong generation bound")
    code, digits = expand(PACKED >> 7)
    require(data["encoded_digits"] == len(digits), "Wrong encoded digit count")
    count = data["segments"]
    require(1 <= count <= MAX_SEGMENTS, "Segment count outside fixed bound")
    cursors = data["cursors"]
    require(type(cursors) is list and len(cursors) == count + 1,
            "Wrong cursor count")
    for current in cursors:
        check_cursor(current)
    initial = [
        [[55, {"lower": 2048, "tags": [31, 223, 607], "ratio": [1, 1]}]],
        code,
    ]
    require(cursors[0] == initial, "Wrong full original initial cursor")
    require(cursors[-1] == [[], 0], "Final cursor is not exactly ([], 0)")
    for index, current in enumerate(cursors):
        require(current[1] == code // (9 ** (FUEL * index)),
                "Wrong remaining instruction code")
        require(index == count or len(current[0]) > 0,
                "Unexpected early empty frontier")

    require(not args.output_root.exists(), "Output root must be fresh")
    require(not args.manifest.exists(), "Manifest path must be fresh")
    destination = args.output_root / MODULE_DIR
    destination.mkdir(parents=True)
    records = []

    def write(name, lines):
        relative = MODULE_DIR / (name + ".lean")
        content = ("\n".join(lines).rstrip() + "\n").encode("utf-8")
        (args.output_root / relative).write_bytes(content)
        records.append(digest_record(relative, content, MODULE + "." + name))

    def prefix(imports, opens):
        return imports + ["", CREDIT, "", "namespace " + NAMESPACE, "",
                          opens, "", LIMITS, ""]

    lines = prefix(["import lemmas.H3SegmentedF2f3.Adapter"],
                   "open WitegForest H3ResidualF2f3 H3SegmentedF2f3")
    for index, current in enumerate(cursors):
        lines.append(f"def cursor{index:03d} : Cursor :=\n  " +
                     cursor_literal(current) + "\n")
    lines.extend([
        "theorem initial : cursor000 =",
        "    ([(55, some ⟨2048, [31, 223, 607], Fraction.one⟩)],",
        f"      WitegNumericInstructions.expand ({PACKED_HEX} >>> 7)) := by decide +kernel",
        "",
        f"theorem cutoff_exact : 2 ^ ({PACKED_HEX} % 128) = {cutoff} := by decide +kernel",
        "",
        "def rowResidual (c : Cursor) : Option Nat :=",
        "  residual WitegSingleExceptions.filter",
        f"    (WitegRawTerminals.valueAt (makeConfig {WIDTH} {EXPONENT} .sixHoles).tailCap",
        f"      (WitegDyadicFast.fastTable {WIDTH} {EXPONENT} {cutoff}))",
        f"    (makeConfig {WIDTH} {EXPONENT} .sixHoles) c.1 c.2",
        "",
        "end " + NAMESPACE,
    ])
    write("Cursors", lines)

    for index in range(count):
        lines = prefix(["import " + MODULE + ".Cursors"], "open H3SegmentedF2f3")
        lines.extend([
            f"theorem segment{index:03d} :",
            f"    checkSegment WitegSingleExceptions.filter {WIDTH} {EXPONENT} .sixHoles",
            f"      {cutoff} {FUEL} cursor{index:03d} cursor{index + 1:03d} = true := by decide +kernel",
            "",
            "end " + NAMESPACE,
        ])
        write(f"Segment{index:03d}", lines)

    lines = prefix(
        [f"import {MODULE}.Segment{index:03d}" for index in range(count)],
        "open WitegForest WitegNumericInstructions WitegRejectedCover\n"
        "open H3ResidualF2f3 H3SegmentedF2f3",
    )
    lines.extend([
        "theorem residual_closed : rowResidual cursor000 = some 0 := by",
        "  calc",
    ])
    for index in range(count):
        left = "rowResidual cursor000" if index == 0 else "_"
        lines.extend([
            f"    {left} = rowResidual cursor{index + 1:03d} :=",
            f"      checkSegment_preserves_residual WitegSingleExceptions.filter {WIDTH} {EXPONENT} .sixHoles",
            f"        {cutoff} {FUEL} cursor{index:03d} cursor{index + 1:03d} segment{index:03d}",
        ])
    lines.extend([
        "    _ = some 0 := rfl",
        "",
        f"theorem position : sixHoleRows[{POSITION}]? = some {WIDTH} ∧",
        f"    sixHolesCells[{POSITION}]? = some {PACKED_HEX} := by decide +kernel",
        "",
        f"theorem accepted : test .sixHoles {WIDTH} {PACKED_HEX} = true := by",
        f"  apply test_of_residual .sixHoles {WIDTH} {PACKED_HEX}",
        "  · decide +kernel",
        "  · decide +kernel",
        "  · decide +kernel",
        "  · decide +kernel",
        "  · rw [cutoff_exact]",
        "    have h := residual_closed",
        "    rw [initial] at h",
        "    exact h",
        "",
        f"theorem closed : (searchMode {WIDTH} {EXPONENT} .sixHoles).unresolved = 0 :=",
        "  single _ _ _ accepted",
        "",
        "end " + NAMESPACE,
    ])
    write("Final", lines)
    axiom_targets = [
        NAMESPACE + ".initial",
        NAMESPACE + ".cutoff_exact",
    ] + [NAMESPACE + f".segment{index:03d}" for index in range(count)] + [
        NAMESPACE + ".residual_closed",
        NAMESPACE + ".position",
        NAMESPACE + ".accepted",
        NAMESPACE + ".closed",
    ]
    manifest = {
        "schema_version": 1,
        "session_id": SESSION,
        "scope": "Exact original H3 row678 only; generated unverified full-cursor obligations",
        "row": 678,
        "w": WIDTH,
        "e": EXPONENT,
        "mode": "sixHoles",
        "original_index": POSITION,
        "certificate": PACKED_HEX,
        "original_source_commit": ORIGINAL_COMMIT,
        "original_source_path": ORIGINAL_PATH,
        "original_source_git_blob": ORIGINAL_BLOB,
        "original_source_sha256": ORIGINAL_SHA256,
        "input_bytes": len(raw),
        "input_sha256": hashlib.sha256(raw).hexdigest(),
        "chunk_fuel": FUEL,
        "max_segments": MAX_SEGMENTS,
        "segments": count,
        "encoded_digits": len(digits),
        "cursor_count": len(cursors),
        "proof_source_bytes": sum(record["bytes"] for record in records),
        "sources": records,
        "axiom_targets": axiom_targets,
        "verified": False,
        "stock_verdict": None,
    }
    args.manifest.parent.mkdir(parents=True, exist_ok=True)
    with args.manifest.open("x", encoding="utf-8", newline="\n") as stream:
        json.dump(manifest, stream, indent=2)
        stream.write("\n")
    print(f"Emitted {len(records)} source modules for {count} full-cursor segments.")
    print("No row proof is accepted until the independent committed-source kernel gate passes.")


if __name__ == "__main__":
    main()
