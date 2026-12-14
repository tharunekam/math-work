#!/usr/bin/env python3
"""Emit literal, independently kernel-checkable certificates for exact row759.

The JSON cursor producer is untrusted.  This emitter produces only constants
and `decide +kernel` obligations over the complete original cursor, followed
by applications of the already proved residual-composition theorem.
"""

import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent
PACKED = "0x76b83da03efb8031e803a3bb5d41bb7ddfbdabaebbbeaeae800c6fed5d5dea03f7ea3daeba3bbd5d1d758faefa00dbeefadbeeefbfab8ddb7751eafadd07d5e8efbd5b6d77ad6ebed7a83eda03fd41fea0dddaf7d776ad183daea31ffd6d7ff55f07803d580f56ddffaf6bedaffeffeabbeafbdbdbaf7ddbdbeaf7af5bed07abad6d37f55d5d5ddbaeb7aeef5001a37df6bafab6d1ded6b5b6bfeffdab63efbbfeb5f6fad6d76da3ada376aeedddbd777bbdefab41f7af6beda3b5f6dad7d5f6d35"
NAMESPACE = "E1052Session026b.Row759"
MODULE = "lemmas.E1052Session026b.Row759"
OUT = ROOT.parent / "source" / "lemmas" / "E1052Session026b" / "Row759"
LIMITS = "set_option maxRecDepth 100000\nset_option maxHeartbeats 30000000\n"
CREDIT = """/-!
Exact original E1052 H3 manifest row759, ordinary8521, position197.
Session: sess-20261214-0607-026b.
The original numerical search/certificate retains the credits in
PureNumericDefault.  Residual composition and cached adapter are by f2f3.
Full-cursor segmentation method is by session7a76; exact row759 by session026b.
Generated data is untrusted; each transition is proved by decide +kernel.
-/
"""


def natural(n):
    assert type(n) is int and n >= 0
    return str(n)


def state(s):
    assert set(s) == {"lower", "tags", "ratio"}
    assert len(s["ratio"]) == 2
    tags = ", ".join(map(natural, s["tags"]))
    ratio = ", ".join(map(natural, s["ratio"]))
    return f"⟨{natural(s['lower'])}, [{tags}], ⟨{ratio}⟩⟩"


def cursor(c):
    assert len(c) == 2
    items = []
    for item in c[0]:
        assert len(item) == 2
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


def main():
    data = json.loads((ROOT / "row759-cursors.json").read_text())
    assert data["session_id"] == "sess-20261214-0607-026b"
    assert (data["row"], data["w"], data["e"], data["mode"], data["position"]) == (759, 8521, 53, "ordinary", 197)
    assert data["packed"] == int(PACKED, 16)
    cutoff = 2 ** (int(PACKED, 16) % 128)
    assert data["cutoff"] == cutoff == 9007199254740992
    code, digits = expand(int(PACKED, 16) >> 7)
    assert len(digits) == data["encoded_actions"] == 1070
    assert data["schema_version"] == 1
    assert data["chunk_fuel"] == 32 and data["max_segments"] == 64
    assert data["fully_terminated"] is True
    segments = data["segments"]
    assert type(segments) is int and 34 <= segments <= 64
    cursors = data["cursors"]
    assert len(cursors) == segments + 1
    assert cursors[0] == [[[55, {"lower": 2048, "tags": [31, 223, 607], "ratio": [1, 1]}]], code]
    assert cursors[-1] == [[], 0]
    for i, c in enumerate(cursors):
        assert c[1] == code // (9 ** min(32 * i, 1070))
        assert i == segments or len(c[0]) > 0
    assert not OUT.exists(), "Refusing to replace generated source directory"
    OUT.mkdir(parents=True)
    paths = []

    def write(name, content):
        path = OUT / (name + ".lean")
        path.write_text(content)
        paths.append(path)

    body = "import lemmas.H3SegmentedF2f3.Adapter\n\n" + CREDIT
    body += f"\nnamespace {NAMESPACE}\n\nopen WitegForest H3ResidualF2f3 H3SegmentedF2f3\n\n" + LIMITS + "\n"
    for i, c in enumerate(cursors):
        body += f"def cursor{i:02} : Cursor :=\n  {cursor(c)}\n\n"
    body += f"theorem initial : cursor00 =\n    ([(55, some ⟨2048, [31, 223, 607], Fraction.one⟩)],\n      WitegNumericInstructions.expand ({PACKED} >>> 7)) := by decide +kernel\n\n"
    body += f"theorem cutoff_exact : 2 ^ ({PACKED} % 128) = {cutoff} := by decide +kernel\n\n"
    body += f"def rowResidual (c : Cursor) : Option Nat :=\n  residual WitegSingleExceptions.filter\n    (WitegRawTerminals.valueAt (makeConfig 8521 53 .ordinary).tailCap\n      (WitegDyadicFast.fastTable 8521 53 {cutoff}))\n    (makeConfig 8521 53 .ordinary) c.1 c.2\n\nend {NAMESPACE}\n"
    write("Cursors", body)

    for i in range(segments):
        body = f"import {MODULE}.Cursors\n\n" + CREDIT
        body += f"\nnamespace {NAMESPACE}\n\nopen H3SegmentedF2f3\n\n" + LIMITS + "\n"
        body += f"theorem segment{i:02} :\n    checkSegment WitegSingleExceptions.filter 8521 53 .ordinary\n      {cutoff} 32 cursor{i:02} cursor{i+1:02} = true := by decide +kernel\n\n"
        body += f"end {NAMESPACE}\n"
        write(f"Segment{i:02}", body)

    body = "".join(f"import {MODULE}.Segment{i:02}\n" for i in range(segments)) + "\n" + CREDIT
    body += f"\nnamespace {NAMESPACE}\n\nopen WitegForest WitegNumericInstructions WitegRejectedCover\nopen H3ResidualF2f3 H3SegmentedF2f3\n\n" + LIMITS + "\n"
    body += "theorem residual_closed : rowResidual cursor00 = some 0 := by\n  calc\n"
    for i in range(segments):
        left = "rowResidual cursor00" if i == 0 else "_"
        body += f"    {left} = rowResidual cursor{i+1:02} :=\n      checkSegment_preserves_residual WitegSingleExceptions.filter 8521 53 .ordinary\n        {cutoff} 32 cursor{i:02} cursor{i+1:02} segment{i:02}\n"
    body += "    _ = some 0 := rfl\n\n"
    body += f"theorem position : ordinaryRows[197]? = some 8521 ∧\n    ordinaryCells[197]? = some {PACKED} := by decide +kernel\n\n"
    body += f"theorem accepted : test .ordinary 8521 {PACKED} = true := by\n  apply test_of_residual .ordinary 8521 {PACKED}\n  · decide +kernel\n  · decide +kernel\n  · decide +kernel\n  · decide +kernel\n  · rw [cutoff_exact]\n    have h := residual_closed\n    rw [initial] at h\n    exact h\n\n"
    body += "theorem closed : (searchMode 8521 53 .ordinary).unresolved = 0 :=\n  single _ _ _ accepted\n\n"
    body += f"end {NAMESPACE}\n"
    write("Final", body)

    manifest = {
        "session_id": data["session_id"],
        "original_manifest_index": 759,
        "original_position": 197,
        "original_source_sha256": hashlib.sha256((ROOT / "original-CellOrdinary8521.lean").read_bytes()).hexdigest(),
        "exact_actions": len(digits),
        "action_counts": {str(d): digits.count(d) for d in sorted(set(digits))},
        "segment_fuel": 32,
        "segments": segments,
        "pending_counts": [len(c[0]) for c in cursors],
        "files": [{"path": str(p.relative_to(ROOT.parent)), "sha256": hashlib.sha256(p.read_bytes()).hexdigest()} for p in paths],
    }
    (ROOT / "row759-generated-manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")
    print(json.dumps({key: value for key, value in manifest.items() if key != "files"}, indent=2))
    print(f"Generated {len(paths)} Lean modules in {OUT}")


if __name__ == "__main__":
    main()
