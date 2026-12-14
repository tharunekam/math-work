#!/usr/bin/env python3
"""Emit literal, independently kernel-checkable certificates for exact row717.

The JSON cursor producer is untrusted.  This emitter produces only constants
and `decide +kernel` obligations over the complete original cursor, followed
by applications of the already proved residual-composition theorem.
"""

import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent
PACKED = "0x76b80eb57d6fa00fb5d60fab77d1db6badbea0fd7506e0ef51f46eb5baff56fa8ef7d5d6fa00ef5bc1f5bbe8375bb7d1dd76d75eefbef6fbd5ffff6f51dda7d5bdff76ff7fdf7fdfeaf7d6800ffb563ac6d00007d7df6f51d803abbaba3aed01d741d6ed77fabb01d5f6bebeadbedfeafbf7ffeffffdffffbffff6bfebabbb7dffff6bdf5ebdbbddef7d5a0ed7db6b5ff5b5ded31"
NAMESPACE = "E1052Session9464.Row717"
MODULE = "lemmas.E1052Session9464.Row717"
OUT = ROOT / "lemmas" / "E1052Session9464" / "Row717"
LIMITS = "set_option maxRecDepth 100000\nset_option maxHeartbeats 30000000\n"
CREDIT = """/-!
Exact original E1052 H3 manifest row717, ordinary3041, position13.
Session: sess-20261214-0558-9464.
The original numerical search/certificate retains the credits in
PureNumericDefault.  Residual composition and cached adapter are by f2f3.
Complete-cursor segmentation method by session7a76; accepted Row656 tools by sessionb74a.
This exact row717 adaptation is by sess-20261214-0558-9464.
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
    data = json.loads((ROOT / "row717-cursors.json").read_text())
    assert data["session_id"] == "sess-20261214-0558-9464"
    assert (data["row"], data["w"], data["e"], data["mode"], data["position"]) == (717, 3041, 53, "ordinary", 13)
    assert data["packed"] == int(PACKED, 16)
    cutoff = 2 ** (int(PACKED, 16) % 128)
    assert data["cutoff"] == cutoff == 562949953421312
    code, digits = expand(int(PACKED, 16) >> 7)
    assert len(digits) == data["actions"] == 851
    assert data["chunk_fuel"] == 32
    cursors = data["cursors"]
    segments = len(cursors) - 1
    assert type(data["segments"]) is int and data["segments"] == segments
    assert data["max_segments"] == 256
    assert (len(digits) + 31) // 32 <= segments <= 256
    assert cursors[0] == [[[55, {"lower": 2048, "tags": [31, 223, 607], "ratio": [1, 1]}]], code]
    assert cursors[-1] == [[], 0]
    for i, c in enumerate(cursors):
        assert c[1] == code // (9 ** min(32 * i, 851))
        assert i == segments or len(c[0]) > 0
    OUT.mkdir(parents=True, exist_ok=True)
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
    body += f"def rowResidual (c : Cursor) : Option Nat :=\n  residual WitegSingleExceptions.filter\n    (WitegRawTerminals.valueAt (makeConfig 3041 53 .ordinary).tailCap\n      (WitegDyadicFast.fastTable 3041 53 {cutoff}))\n    (makeConfig 3041 53 .ordinary) c.1 c.2\n\nend {NAMESPACE}\n"
    write("Cursors", body)

    for i in range(segments):
        body = f"import {MODULE}.Cursors\n\n" + CREDIT
        body += f"\nnamespace {NAMESPACE}\n\nopen H3SegmentedF2f3\n\n" + LIMITS + "\n"
        body += f"theorem segment{i:02} :\n    checkSegment WitegSingleExceptions.filter 3041 53 .ordinary\n      {cutoff} 32 cursor{i:02} cursor{i+1:02} = true := by decide +kernel\n\n"
        body += f"end {NAMESPACE}\n"
        write(f"Segment{i:02}", body)

    body = "".join(f"import {MODULE}.Segment{i:02}\n" for i in range(segments)) + "\n" + CREDIT
    body += f"\nnamespace {NAMESPACE}\n\nopen WitegForest WitegNumericInstructions WitegRejectedCover\nopen H3ResidualF2f3 H3SegmentedF2f3\n\n" + LIMITS + "\n"
    body += "theorem residual_closed : rowResidual cursor00 = some 0 := by\n  calc\n"
    for i in range(segments):
        left = "rowResidual cursor00" if i == 0 else "_"
        body += f"    {left} = rowResidual cursor{i+1:02} :=\n      checkSegment_preserves_residual WitegSingleExceptions.filter 3041 53 .ordinary\n        {cutoff} 32 cursor{i:02} cursor{i+1:02} segment{i:02}\n"
    body += "    _ = some 0 := rfl\n\n"
    body += f"theorem position : ordinaryRows[13]? = some 3041 ∧\n    ordinaryCells[13]? = some {PACKED} := by decide +kernel\n\n"
    body += f"theorem accepted : test .ordinary 3041 {PACKED} = true := by\n  apply test_of_residual .ordinary 3041 {PACKED}\n  · decide +kernel\n  · decide +kernel\n  · decide +kernel\n  · decide +kernel\n  · rw [cutoff_exact]\n    have h := residual_closed\n    rw [initial] at h\n    exact h\n\n"
    body += "theorem closed : (searchMode 3041 53 .ordinary).unresolved = 0 :=\n  single _ _ _ accepted\n\n"
    body += f"end {NAMESPACE}\n"
    write("Final", body)

    manifest = {
        "session_id": data["session_id"],
        "original_manifest_index": 717,
        "original_position": 13,
        "original_source_sha256": "fb3494809dd25ac4346ae4699594cd83fb0315299563a50af9ac2893e98b6b41",
        "exact_actions": len(digits),
        "action_counts": {str(d): digits.count(d) for d in sorted(set(digits))},
        "segment_fuel": 32,
        "segments": segments,
        "max_segments": 256,
        "verified": False,
        "action_count_semantics": "encoded base-9 digits; executed transitions may include zero-code tail work",
        "pending_counts": [len(c[0]) for c in cursors],
        "files": [{"path": str(p.relative_to(ROOT)), "sha256": hashlib.sha256(p.read_bytes()).hexdigest()} for p in paths],
    }
    (ROOT / "row717-generated-manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")
    print(json.dumps({key: value for key, value in manifest.items() if key != "files"}, indent=2))
    print(f"Generated {len(paths)} Lean modules in {OUT}")


if __name__ == "__main__":
    main()
