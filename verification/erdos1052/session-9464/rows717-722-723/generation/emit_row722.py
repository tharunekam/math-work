#!/usr/bin/env python3
"""Emit literal, independently kernel-checkable certificates for exact row722.

The JSON cursor producer is untrusted.  This emitter produces only constants
and `decide +kernel` obligations over the complete original cursor, followed
by applications of the already proved residual-composition theorem.
Adapted from b74a's successful row667 packet and 7a76's segmentation method.
Encoded instruction counts do not assert terminal action counts.
"""

import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent
PACKED = "0x1dae3e803ebd0001f58ebea00f47d75ff51deb7aebf5ff5ff5adebeafabefa800000ddaf7d7d58eb5f6bdafabeb5a3ab6f7d4751f5afad75b7b5dafb6befeea00c18e8fab1d5ebd6bf77bdff5ff6afabaedaf6baddbb68ed6bfeffb7bdeaffb7afabea37dbad63800ed1ddb5f7d56806dd77af57d5bf575d6eb5ed7dff57576eddad6ebaed7b5befebfb77bb7bdf568ec76d77b6d6beaed36"
NAMESPACE = "E1052Session9464.Row722"
MODULE = "lemmas.E1052Session9464.Row722"
OUT = ROOT / "lemmas" / "E1052Session9464" / "Row722"
MAX_SEGMENTS = 256
LIMITS = "set_option maxRecDepth 100000\nset_option maxHeartbeats 30000000\n"
CREDIT = """/-!
Exact original E1052 H3 manifest row722, ordinary13249, position382.
Session: sess-20261214-0558-9464.
The original numerical search/certificate retains the credits in
PureNumericDefault.  Residual composition and cached adapter are by f2f3.
This row adaptation is by session9464 from sessionb74a's successful row667;
full-cursor segmentation method by session7a76.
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
    data = json.loads((ROOT / "row722-cursors.json").read_text())
    assert data["session_id"] == "sess-20261214-0558-9464"
    assert (data["row"], data["w"], data["e"], data["mode"], data["position"]) == (722, 13249, 53, "ordinary", 382)
    assert data["packed"] == int(PACKED, 16)
    cutoff = 2 ** (int(PACKED, 16) % 128)
    assert data["cutoff"] == cutoff == 18014398509481984
    code, digits = expand(int(PACKED, 16) >> 7)
    assert len(digits) == data["actions"] == 840
    assert data["chunk_fuel"] == 32
    assert data["max_segments"] == MAX_SEGMENTS
    cursors = data["cursors"]
    assert type(cursors) is list
    segments = len(cursors) - 1
    assert 1 <= segments <= MAX_SEGMENTS
    assert type(data["segments"]) is int and data["segments"] == segments
    assert cursors[0] == [[[55, {"lower": 2048, "tags": [31, 223, 607], "ratio": [1, 1]}]], code]
    assert cursors[-1] == [[], 0]
    for i, c in enumerate(cursors):
        assert type(c) is list and len(c) == 2 and type(c[0]) is list
        assert type(c[1]) is int and c[1] >= 0
        assert c[1] == code // (9 ** (32 * i))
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
    body += f"def rowResidual (c : Cursor) : Option Nat :=\n  residual WitegSingleExceptions.filter\n    (WitegRawTerminals.valueAt (makeConfig 13249 53 .ordinary).tailCap\n      (WitegDyadicFast.fastTable 13249 53 {cutoff}))\n    (makeConfig 13249 53 .ordinary) c.1 c.2\n\nend {NAMESPACE}\n"
    write("Cursors", body)

    for i in range(segments):
        body = f"import {MODULE}.Cursors\n\n" + CREDIT
        body += f"\nnamespace {NAMESPACE}\n\nopen H3SegmentedF2f3\n\n" + LIMITS + "\n"
        body += f"theorem segment{i:02} :\n    checkSegment WitegSingleExceptions.filter 13249 53 .ordinary\n      {cutoff} 32 cursor{i:02} cursor{i+1:02} = true := by decide +kernel\n\n"
        body += f"end {NAMESPACE}\n"
        write(f"Segment{i:02}", body)

    body = "".join(f"import {MODULE}.Segment{i:02}\n" for i in range(segments)) + "\n" + CREDIT
    body += f"\nnamespace {NAMESPACE}\n\nopen WitegForest WitegNumericInstructions WitegRejectedCover\nopen H3ResidualF2f3 H3SegmentedF2f3\n\n" + LIMITS + "\n"
    body += "theorem residual_closed : rowResidual cursor00 = some 0 := by\n  calc\n"
    for i in range(segments):
        left = "rowResidual cursor00" if i == 0 else "_"
        body += f"    {left} = rowResidual cursor{i+1:02} :=\n      checkSegment_preserves_residual WitegSingleExceptions.filter 13249 53 .ordinary\n        {cutoff} 32 cursor{i:02} cursor{i+1:02} segment{i:02}\n"
    body += "    _ = some 0 := rfl\n\n"
    body += f"theorem position : ordinaryRows[382]? = some 13249 ∧\n    ordinaryCells[382]? = some {PACKED} := by decide +kernel\n\n"
    body += f"theorem accepted : test .ordinary 13249 {PACKED} = true := by\n  apply test_of_residual .ordinary 13249 {PACKED}\n  · decide +kernel\n  · decide +kernel\n  · decide +kernel\n  · decide +kernel\n  · rw [cutoff_exact]\n    have h := residual_closed\n    rw [initial] at h\n    exact h\n\n"
    body += "theorem closed : (searchMode 13249 53 .ordinary).unresolved = 0 :=\n  single _ _ _ accepted\n\n"
    body += f"end {NAMESPACE}\n"
    write("Final", body)

    manifest = {
        "session_id": data["session_id"],
        "original_manifest_index": 722,
        "original_position": 382,
        "original_source_sha256": "bd0b8898268e4dd2c5878c77b4c93e6af032d341b0811a8d36e107f0d5f1114b",
        "exact_actions": len(digits),
        "action_counts": {str(d): digits.count(d) for d in sorted(set(digits))},
        "segment_fuel": 32,
        "segments": segments,
        "max_segments": MAX_SEGMENTS,
        "pending_counts": [len(c[0]) for c in cursors],
        "files": [{"path": str(p.relative_to(ROOT)), "sha256": hashlib.sha256(p.read_bytes()).hexdigest()} for p in paths],
    }
    (ROOT / "row722-generated-manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")
    print(json.dumps({key: value for key, value in manifest.items() if key != "files"}, indent=2))
    print(f"Generated {len(paths)} Lean modules in {OUT}")


if __name__ == "__main__":
    main()
