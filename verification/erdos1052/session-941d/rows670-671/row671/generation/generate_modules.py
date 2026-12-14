#!/usr/bin/env python3
"""Emit row671 full-cursor candidates. No emitted transition is trusted data."""
import argparse
import hashlib
import json
from pathlib import Path

PACKED = "0x371f4007a26fabeb7ff7ffd5f6f7d5dafaa1fa3ebeb47beb7ebdff5ffffff7fffffd57d5d7debdaeda00003d00768f6bd7401bbd7afb1bafb77baeef7f5f6ef7eff5dfffffffeffffbfffffffffffffffebbfffdffffffff5ffffffff7fffffffffffffffeabb5bea376aeededebbbddef7d5a3b1dafb6d6beaed2c"
SESSION = "sess-20261214-0559-941d"
NAMESPACE = "E1052Session941d.Row671"
MODULE = "lemmas.E1052Session941d.Row671"
ORIGINAL_NAMESPACE = "E1052H3Ced9.Remaining.Ordinary6761"
ORIGINAL_SOURCE_SHA256 = "752a3992c7e9ece9725cc0846a009ca86c1fe67e110d8748ff97974e09ef81e9"
SEGMENTS = 25
FUEL = 32
ENCODED_ACTIONS = 776
CUTOFF = 17592186044416
LIMITS = "set_option maxRecDepth 100000\nset_option maxHeartbeats 30000000\n"
CREDIT = """/-!
Exact original E1052 H3 manifest row671, ordinary6761, table position136.
Session: sess-20261214-0559-941d.
Original Witeg, d425, ced9 and contributor attribution in PureNumericDefault
and the frozen row is preserved. Exact residual/cache interfaces are by f2f3.
The fuel32 literal-segmentation method is session7a76's accepted Row607 method.
Row671 adaptation is by session941d. Every complete transition is independently
checked by decide +kernel; generated cursor data supplies no proof premise.
-/
"""


def natural(n):
    assert type(n) is int and n >= 0
    return str(n)


def state(s):
    assert type(s) is dict and set(s) == {"lower", "tags", "ratio"}
    assert type(s["tags"]) is list
    assert type(s["ratio"]) is list and len(s["ratio"]) == 2
    tags = ", ".join(map(natural, s["tags"]))
    ratio = ", ".join(map(natural, s["ratio"]))
    return f"⟨{natural(s['lower'])}, [{tags}], ⟨{ratio}⟩⟩"


def cursor(c):
    assert type(c) is list and len(c) == 2 and type(c[0]) is list
    items = []
    for item in c[0]:
        assert type(item) is list and len(item) == 2
        depth, value = item
        term = "none" if value is None else "some " + state(value)
        items.append(f"({natural(depth)}, {term})")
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


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--cursors", required=True, type=Path)
    cli.add_argument("--output-root", required=True, type=Path,
                     help="a new, empty generation directory")
    args = cli.parse_args()
    raw = args.cursors.read_bytes()
    data = json.loads(raw)
    assert data["session_id"] == SESSION
    assert (data["row"], data["w"], data["e"], data["mode"], data["position"]) == (
        671, 6761, 53, "ordinary", 136)
    assert data["packed"] == int(PACKED, 16)
    cutoff = 2 ** (int(PACKED, 16) % 128)
    assert data["cutoff"] == cutoff == CUTOFF
    code, digits = expand(int(PACKED, 16) >> 7)
    assert len(digits) == data["encoded_actions"] == ENCODED_ACTIONS
    assert data["chunk_fuel"] == FUEL
    cursors = data["cursors"]
    assert len(cursors) == SEGMENTS + 1
    assert cursors[0] == [
        [[55, {"lower": 2048, "tags": [31, 223, 607], "ratio": [1, 1]}]], code]
    assert cursors[-1] == [[], 0]
    for i, c in enumerate(cursors):
        cursor(c)  # Validate every stored depth/state/rational/code field.
        assert c[1] == code // (9 ** min(FUEL * i, ENCODED_ACTIONS))
        assert i == SEGMENTS or len(c[0]) > 0
    args.output_root.mkdir(parents=True, exist_ok=False)
    out = args.output_root / "lemmas" / "E1052Session941d" / "Row671"
    out.mkdir(parents=True)
    paths = []

    def write(name, content):
        path = out / (name + ".lean")
        path.write_text(content, encoding="utf-8", newline="\n")
        paths.append(path)

    body = "import lemmas.H3SegmentedF2f3.Adapter\n\n" + CREDIT
    body += f"\nnamespace {NAMESPACE}\n\n"
    body += "open WitegForest H3ResidualF2f3 H3SegmentedF2f3\n\n" + LIMITS + "\n"
    for i, c in enumerate(cursors):
        body += f"def cursor{i:02} : Cursor :=\n  {cursor(c)}\n\n"
    body += f"theorem initial : cursor00 =\n"
    body += "    ([(55, some ⟨2048, [31, 223, 607], Fraction.one⟩)],\n"
    body += f"      WitegNumericInstructions.expand ({PACKED} >>> 7)) := by decide +kernel\n\n"
    body += f"theorem cutoff_exact : 2 ^ ({PACKED} % 128) = {CUTOFF} := by decide +kernel\n\n"
    body += "def rowResidual (c : Cursor) : Option Nat :=\n"
    body += "  residual WitegSingleExceptions.filter\n"
    body += "    (WitegRawTerminals.valueAt (makeConfig 6761 53 .ordinary).tailCap\n"
    body += f"      (WitegDyadicFast.fastTable 6761 53 {CUTOFF}))\n"
    body += "    (makeConfig 6761 53 .ordinary) c.1 c.2\n\n"
    body += f"end {NAMESPACE}\n"
    write("Cursors", body)

    for i in range(SEGMENTS):
        body = f"import {MODULE}.Cursors\n\n" + CREDIT
        body += f"\nnamespace {NAMESPACE}\n\nopen H3SegmentedF2f3\n\n" + LIMITS + "\n"
        body += f"theorem segment{i:02} :\n"
        body += "    checkSegment WitegSingleExceptions.filter 6761 53 .ordinary\n"
        body += f"      {CUTOFF} {FUEL} cursor{i:02} cursor{i+1:02} = true := by decide +kernel\n\n"
        body += f"end {NAMESPACE}\n"
        write(f"Segment{i:02}", body)

    body = "".join(f"import {MODULE}.Segment{i:02}\n" for i in range(SEGMENTS))
    body += "\n" + CREDIT + f"\nnamespace {NAMESPACE}\n\n"
    body += "open WitegForest WitegNumericInstructions WitegRejectedCover\n"
    body += "open H3ResidualF2f3 H3SegmentedF2f3\n\n" + LIMITS + "\n"
    body += "theorem residual_closed : rowResidual cursor00 = some 0 := by\n  calc\n"
    for i in range(SEGMENTS):
        left = "rowResidual cursor00" if i == 0 else "_"
        body += f"    {left} = rowResidual cursor{i+1:02} :=\n"
        body += "      checkSegment_preserves_residual WitegSingleExceptions.filter 6761 53 .ordinary\n"
        body += f"        {CUTOFF} {FUEL} cursor{i:02} cursor{i+1:02} segment{i:02}\n"
    body += "    _ = some 0 := rfl\n\n"
    position = f"ordinaryRows[136]? = some 6761 ∧\n    ordinaryCells[136]? = some {PACKED}"
    acceptance = f"test .ordinary 6761 {PACKED} = true"
    closure = "(searchMode 6761 53 .ordinary).unresolved = 0"
    body += f"theorem position : {position} := by decide +kernel\n\n"
    body += f"theorem accepted : {acceptance} := by\n"
    body += f"  apply test_of_residual .ordinary 6761 {PACKED}\n"
    body += "  · decide +kernel\n" * 4
    body += "  · rw [cutoff_exact]\n    have h := residual_closed\n"
    body += "    rw [initial] at h\n    exact h\n\n"
    body += f"theorem closed : {closure} :=\n  single _ _ _ accepted\n\n"
    body += f"end {NAMESPACE}\n\n"
    body += "/- Compatibility names retain the original literal theorem triple. -/\n"
    body += f"namespace {ORIGINAL_NAMESPACE}\n\n"
    body += "open WitegForest WitegNumericInstructions WitegRejectedCover\n\n"
    for name, statement in [("position", position), ("accepted", acceptance), ("closed", closure)]:
        body += f"theorem {name} : {statement} :=\n  {NAMESPACE}.{name}\n\n"
    body += f"end {ORIGINAL_NAMESPACE}\n"
    write("Final", body)

    body = f"import {MODULE}.Final\n\nset_option autoImplicit false\n\n"
    exact = {
        "position": (
            "_root_.WitegRejectedCover.ordinaryRows[136]? = some 6761 ∧\n"
            f"    _root_.WitegNumericInstructions.ordinaryCells[136]? = some {PACKED}"),
        "accepted": (
            f"_root_.WitegNumericInstructions.test .ordinary 6761 {PACKED} = true"),
        "closed": (
            "(_root_.WitegForest.searchMode 6761 53 .ordinary).unresolved = 0"),
    }
    body += "namespace E1052Session941d.Row671Contract\n\n"
    for namespace, prefix in ((NAMESPACE, ""), (ORIGINAL_NAMESPACE, "original_")):
        for name, statement in exact.items():
            body += f"theorem {prefix}{name}_exact : {statement} :=\n"
            body += f"  _root_.{namespace}.{name}\n\n"
    body += "end E1052Session941d.Row671Contract\n"
    write("Contract", body)

    manifest = {
        "session_id": SESSION, "status": "GENERATED_CANDIDATES_NOT_LEAN_ACCEPTANCE",
        "original_manifest_index": 671, "original_position": 136,
        "base": 6761, "exponent": 53, "mode": "ordinary",
        "original_source_commit": "61fa3e91347285df3e135ed9ecc204f34b9a0f56",
        "original_source_path": "lemmas/E1052H3Ced9/remaining/CellOrdinary6761.lean",
        "original_source_sha256": ORIGINAL_SOURCE_SHA256,
        "packed_hex": PACKED, "cutoff": CUTOFF,
        "encoded_actions": len(digits),
        "action_counts": {str(d): digits.count(d) for d in sorted(set(digits))},
        "segment_fuel": FUEL, "segments": SEGMENTS,
        "executed_action_upper_bound": FUEL * SEGMENTS,
        "pending_counts": [len(c[0]) for c in cursors],
        "cursor_input_sha256": hashlib.sha256(raw).hexdigest(),
        "terminal_cursor": cursors[-1],
        "original_targets": [ORIGINAL_NAMESPACE + "." + n for n in exact],
        "files": [{
            "path": p.relative_to(args.output_root).as_posix(),
            "bytes": p.stat().st_size,
            "sha256": hashlib.sha256(p.read_bytes()).hexdigest(),
        } for p in paths],
    }
    (args.output_root / "row671-generated-manifest.json").write_text(
        json.dumps(manifest, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({k: v for k, v in manifest.items() if k != "files"}, indent=2))
    print(f"Generated {len(paths)} Lean candidate modules in {out}")


if __name__ == "__main__":
    main()
