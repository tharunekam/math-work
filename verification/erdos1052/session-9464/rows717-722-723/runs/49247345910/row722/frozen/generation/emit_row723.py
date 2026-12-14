#!/usr/bin/env python3
"""Emit literal, independently kernel-checkable certificates for exact row723.

The JSON cursor producer is untrusted.  This emitter produces only constants
and `decide +kernel` obligations over the complete original cursor, followed
by applications of the already proved residual-composition theorem.
Encoded instruction count is metadata.  The actual segment count is accepted
only with complete literal cursors ending at exactly ([], 0).
"""

import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent
PACKED = "0x3debd7d60000000e800ec631ff501bbdf5ef6eeb58fbeaeb63fead7dbd5b6bab7d76f7d503c7ad6d8eaeebb7d7b4060eedafabedd407768eaebb5bd7fd5f57abfffeabb5ddaeda3feffffad1d75b475d5ddaf7dea07e8ebb5ddbdbef51d76800f4775d7df5777ddf5f6edad6d8ebadf7dafbed76edebdebbd7bef7fda7d5b1ebd6dbff55bbaeefdf77fdead1f7fd5e8ddaebd75eb7ddbab5b39"
NAMESPACE = "E1052Session9464.Row723"
MODULE = "lemmas.E1052Session9464.Row723"
OUT = ROOT / "lemmas" / "E1052Session9464" / "Row723"
LIMITS = "set_option maxRecDepth 100000\nset_option maxHeartbeats 30000000\n"
CREDIT = """/-!
Exact original E1052 H3 manifest row723, sixHoles7517, position24.
Session: sess-20261214-0558-9464.
The original numerical search/certificate retains the credits in
PureNumericDefault.  Residual composition and cached adapter are by f2f3.
The generator/emitter is adapted from sessionb74a; segmentation method by session7a76.
This row packet is by sess-20261214-0558-9464; inherited authorship is preserved.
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
    data = json.loads((ROOT / "row723-cursors.json").read_text())
    assert data["session_id"] == "sess-20261214-0558-9464"
    assert (data["row"], data["w"], data["e"], data["mode"], data["position"]) == (723, 7517, 53, "sixHoles", 24)
    assert data["packed"] == int(PACKED, 16)
    cutoff = 2 ** (int(PACKED, 16) % 128)
    assert data["cutoff"] == cutoff == 144115188075855872
    code, digits = expand(int(PACKED, 16) >> 7)
    assert len(digits) == data["actions"] == data["encoded_digits"] == 856
    assert {d: digits.count(d) for d in (0, 1, 8)} == {0: 60, 1: 303, 8: 493}
    assert data["chunk_fuel"] == 32
    cursors = data["cursors"]
    segments = len(cursors) - 1
    assert type(data["segments"]) is int
    assert data["segments"] == segments
    assert (len(digits) + 31) // 32 <= segments <= 256
    assert data["max_segments"] == 256
    assert cursors[0] == [[[55, {"lower": 2048, "tags": [31, 223, 607], "ratio": [1, 1]}]], code]
    assert cursors[-1] == [[], 0]
    for i, c in enumerate(cursors):
        assert c[1] == code // (9 ** min(32 * i, 856))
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
    body += f"def rowResidual (c : Cursor) : Option Nat :=\n  residual WitegSingleExceptions.filter\n    (WitegRawTerminals.valueAt (makeConfig 7517 53 .sixHoles).tailCap\n      (WitegDyadicFast.fastTable 7517 53 {cutoff}))\n    (makeConfig 7517 53 .sixHoles) c.1 c.2\n\nend {NAMESPACE}\n"
    write("Cursors", body)

    for i in range(segments):
        body = f"import {MODULE}.Cursors\n\n" + CREDIT
        body += f"\nnamespace {NAMESPACE}\n\nopen H3SegmentedF2f3\n\n" + LIMITS + "\n"
        body += f"theorem segment{i:02} :\n    checkSegment WitegSingleExceptions.filter 7517 53 .sixHoles\n      {cutoff} 32 cursor{i:02} cursor{i+1:02} = true := by decide +kernel\n\n"
        body += f"end {NAMESPACE}\n"
        write(f"Segment{i:02}", body)

    body = "".join(f"import {MODULE}.Segment{i:02}\n" for i in range(segments)) + "\n" + CREDIT
    body += f"\nnamespace {NAMESPACE}\n\nopen WitegForest WitegNumericInstructions WitegRejectedCover\nopen H3ResidualF2f3 H3SegmentedF2f3\n\n" + LIMITS + "\n"
    body += "theorem residual_closed : rowResidual cursor00 = some 0 := by\n  calc\n"
    for i in range(segments):
        left = "rowResidual cursor00" if i == 0 else "_"
        body += f"    {left} = rowResidual cursor{i+1:02} :=\n      checkSegment_preserves_residual WitegSingleExceptions.filter 7517 53 .sixHoles\n        {cutoff} 32 cursor{i:02} cursor{i+1:02} segment{i:02}\n"
    body += "    _ = some 0 := rfl\n\n"
    body += f"theorem position : sixHoleRows[24]? = some 7517 ∧\n    sixHolesCells[24]? = some {PACKED} := by decide +kernel\n\n"
    body += f"theorem accepted : test .sixHoles 7517 {PACKED} = true := by\n  apply test_of_residual .sixHoles 7517 {PACKED}\n  · decide +kernel\n  · decide +kernel\n  · decide +kernel\n  · decide +kernel\n  · rw [cutoff_exact]\n    have h := residual_closed\n    rw [initial] at h\n    exact h\n\n"
    body += "theorem closed : (searchMode 7517 53 .sixHoles).unresolved = 0 :=\n  single _ _ _ accepted\n\n"
    body += f"end {NAMESPACE}\n"
    write("Final", body)

    manifest = {
        "session_id": data["session_id"],
        "original_manifest_index": 723,
        "original_position": 24,
        "original_source_sha256": "cc57be428e237e788ee0c0d753c6127ce36a26f953a5849da7ee87a65f0f3e8a",
        "exact_actions": len(digits),
        "encoded_digits": len(digits),
        "instruction_count_semantics": "Encoded base-9 digits only; actual terminal steps are not inferred from this count.",
        "action_counts": {str(d): digits.count(d) for d in sorted(set(digits))},
        "segment_fuel": 32,
        "segments": segments,
        "max_segments": 256,
        "pending_counts": [len(c[0]) for c in cursors],
        "files": [{"path": str(p.relative_to(ROOT)), "sha256": hashlib.sha256(p.read_bytes()).hexdigest()} for p in paths],
    }
    (ROOT / "row723-generated-manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")
    print(json.dumps({key: value for key, value in manifest.items() if key != "files"}, indent=2))
    print(f"Generated {len(paths)} Lean modules in {OUT}")


if __name__ == "__main__":
    main()
