#!/usr/bin/env python3
"""Emit original-row762 full-cursor obligations, never an acceptance receipt.

The Lean producer is untrusted. Every transition retains every original stored
field and must pass decide +kernel. The final proof applies the accepted original
residual-composition and cached interfaces. Python preserves exact large integers.
"""
import argparse
import hashlib
import json
from pathlib import Path

SESSION = "sess-20261214-0559-941d"
PACKED = "0x3a00ebebadeb6bdfa83abd4f68fa37daefafdfbf6bed018eb5ebfbfbdafef6bed5eae0000e8e8eedfb63e837d5b77aebf6c7fd5b7dea3efb53daeaddeda3b68dfb701d6f5d6f5b01d7d1beb5eb77d1d1d1ddbf6c7d06fab6ef5d7ed8ffab6fbd7df6fbf7ef6f6fbdbdf7df6f5fda80fbeaeb6edaf5ff6ad8f7f575dafafadaedb475b46ed5ddbdbd7778003eda26ededafb6bdb68ed7a02075756dafbfdafb5afb5d6b7f7b1ddebf5eafeff6ddeddef7d5a3b5daef6deafb60f51b1d6d75adaeadd31"
NAMESPACE = "E1052Session941d.Row762"
MODULE = "lemmas.E1052Session941d.Row762"
ORIGINAL_NAMESPACE = "E1052H3Ced9.Remaining.Ordinary21617"
FUEL = 16
ENCODED_ACTIONS = 1085
LIMITS = "set_option maxRecDepth 100000\nset_option maxHeartbeats 30000000\n"
CREDIT = """/-!
Exact original E1052 H3 packet762, ordinary21617, table position716.
Session: sess-20261214-0559-941d.
Original numerical search/certificate credit is retained in PureNumericDefault.
Residual composition and cached adapter: f2f3.
Full-cursor segmentation method: session7a76's accepted Row607.
This row adaptation uses unchanged original arithmetic and certificates.
Generated data is untrusted; each transition is proved by decide +kernel.
-/
"""


def require(condition, message):
    if not condition:
        raise ValueError(message)


def unique_object(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, "Duplicate JSON key")
        result[key] = value
    return result


def natural(n):
    require(type(n) is int and n >= 0, "Expected an exact natural number")
    return str(n)


def state(s):
    require(type(s) is dict and set(s) == {"lower", "tags", "ratio"},
            "Unexpected state fields")
    require(type(s["tags"]) is list, "Tags must preserve their ordered list")
    require(type(s["ratio"]) is list and len(s["ratio"]) == 2,
            "Expected exact numerator and denominator")
    tags = ", ".join(natural(x) for x in s["tags"])
    ratio = ", ".join(natural(x) for x in s["ratio"])
    return f"⟨{natural(s['lower'])}, [{tags}], ⟨{ratio}⟩⟩"


def cursor(c):
    require(type(c) is list and len(c) == 2 and type(c[0]) is list,
            "Expected complete cursor")
    items = []
    for item in c[0]:
        require(type(item) is list and len(item) == 2, "Expected complete pending item")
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
    code = 0
    for digit in reversed(digits):
        code = digit + 9 * code
    return code, digits


def binding(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--cursors", required=True)
    ap.add_argument("--output", required=True)
    args = ap.parse_args()
    raw = Path(args.cursors).read_bytes()
    data = json.loads(raw, object_pairs_hook=unique_object,
                      parse_constant=lambda x: (_ for _ in ()).throw(ValueError(x)))
    require(set(data) == {"session_id", "row", "w", "e", "mode", "position", "packed",
                         "cutoff", "encoded_actions", "chunk_fuel", "segments", "cursors"},
            "Unexpected generator schema")
    require(data["session_id"] == SESSION, "Wrong session")
    require((data["row"], data["w"], data["e"], data["mode"], data["position"]) ==
            (762, 21617, 53, "ordinary", 716), "Wrong original case")
    require(type(data["packed"]) is int and data["packed"] == int(PACKED, 16),
            "Original packed certificate mismatch")
    cutoff = 2 ** (int(PACKED, 16) % 128)
    require(data["cutoff"] == cutoff == 562949953421312, "Wrong original cutoff")
    code, digits = expand(int(PACKED, 16) >> 7)
    require(len(digits) == data["encoded_actions"] == ENCODED_ACTIONS,
            "Wrong encoded instruction count")
    require(data["chunk_fuel"] == FUEL, "Wrong bounded segment fuel")
    cursors = data["cursors"]
    require(type(cursors) is list and 2 <= len(cursors) <= 513, "Invalid cursor count")
    count = len(cursors) - 1
    require(type(data["segments"]) is int and data["segments"] == count,
            "Segment count mismatch")
    require(count * FUEL >= ENCODED_ACTIONS, "Instruction prefix is incomplete")
    require(cursors[0] == [[[55, {"lower": 2048, "tags": [31, 223, 607], "ratio": [1, 1]}]], code],
            "Wrong original initial full cursor")
    require(cursors[-1] == [[], 0], "Final full cursor must be exactly ([], 0)")
    for i, c in enumerate(cursors):
        cursor(c)
        require(c[1] == code // (9 ** (FUEL * i)), "Wrong original remaining code")
        require(i == count or len(c[0]) > 0, "Early empty work cursor")
    root = Path(args.output).resolve()
    root.mkdir(parents=True, exist_ok=True)
    require(not any(root.iterdir()), "Generation output must initially be empty")
    out = root / "lemmas" / "E1052Session941d" / "Row762"
    out.mkdir(parents=True)
    files = []

    def write(name, content):
        path = out / (name + ".lean")
        encoded = content.encode("utf-8")
        with path.open("xb") as stream:
            stream.write(encoded)
        files.append({"path": path.relative_to(root).as_posix(), **binding(encoded),
                      "content": content})

    body = "import lemmas.H3SegmentedF2f3.Adapter\n\n" + CREDIT
    body += f"\nnamespace {NAMESPACE}\n\nopen WitegForest H3ResidualF2f3 H3SegmentedF2f3\n\n" + LIMITS + "\n"
    for i, c in enumerate(cursors):
        body += f"def cursor{i:02} : Cursor :=\n  {cursor(c)}\n\n"
    body += f"theorem initial : cursor00 =\n    ([(55, some ⟨2048, [31, 223, 607], Fraction.one⟩)],\n      WitegNumericInstructions.expand ({PACKED} >>> 7)) := by decide +kernel\n\n"
    body += f"theorem cutoff_exact : 2 ^ ({PACKED} % 128) = {cutoff} := by decide +kernel\n\n"
    body += f"def rowResidual (c : Cursor) : Option Nat :=\n  residual WitegSingleExceptions.filter\n    (WitegRawTerminals.valueAt (makeConfig 21617 53 .ordinary).tailCap\n      (WitegDyadicFast.fastTable 21617 53 {cutoff}))\n    (makeConfig 21617 53 .ordinary) c.1 c.2\n\nend {NAMESPACE}\n"
    write("Cursors", body)

    for i in range(count):
        body = f"import {MODULE}.Cursors\n\n" + CREDIT
        body += f"\nnamespace {NAMESPACE}\n\nopen H3SegmentedF2f3\n\n" + LIMITS + "\n"
        body += f"theorem segment{i:02} :\n    checkSegment WitegSingleExceptions.filter 21617 53 .ordinary\n      {cutoff} {FUEL} cursor{i:02} cursor{i+1:02} = true := by decide +kernel\n\n"
        body += f"end {NAMESPACE}\n"
        write(f"Segment{i:02}", body)

    body = "".join(f"import {MODULE}.Segment{i:02}\n" for i in range(count)) + "\n" + CREDIT
    body += f"\nnamespace {NAMESPACE}\n\nopen WitegForest WitegNumericInstructions WitegRejectedCover\nopen H3ResidualF2f3 H3SegmentedF2f3\n\n" + LIMITS + "\n"
    body += "theorem residual_closed : rowResidual cursor00 = some 0 := by\n  calc\n"
    for i in range(count):
        left = "rowResidual cursor00" if i == 0 else "_"
        body += f"    {left} = rowResidual cursor{i+1:02} :=\n      checkSegment_preserves_residual WitegSingleExceptions.filter 21617 53 .ordinary\n        {cutoff} {FUEL} cursor{i:02} cursor{i+1:02} segment{i:02}\n"
    body += "    _ = some 0 := rfl\n\n"
    body += f"theorem position : ordinaryRows[716]? = some 21617 ∧\n    ordinaryCells[716]? = some {PACKED} := by decide +kernel\n\n"
    body += f"theorem accepted : test .ordinary 21617 {PACKED} = true := by\n  apply test_of_residual .ordinary 21617 {PACKED}\n  · decide +kernel\n  · decide +kernel\n  · decide +kernel\n  · decide +kernel\n  · rw [cutoff_exact]\n    have h := residual_closed\n    rw [initial] at h\n    exact h\n\n"
    body += "theorem closed : (searchMode 21617 53 .ordinary).unresolved = 0 :=\n  single _ _ _ accepted\n\n"
    body += f"end {NAMESPACE}\n"
    body += "\n/- Original literal theorem names; no new assumptions. -/\n"
    body += f"namespace {ORIGINAL_NAMESPACE}\n\n"
    body += "open WitegForest WitegNumericInstructions WitegRejectedCover\n\n"
    body += f"theorem position : ordinaryRows[716]? = some 21617 ∧\n"
    body += f"    ordinaryCells[716]? = some {PACKED} :=\n  {NAMESPACE}.position\n\n"
    body += f"theorem accepted : test .ordinary 21617 {PACKED} = true :=\n"
    body += f"  {NAMESPACE}.accepted\n\n"
    body += "theorem closed : (searchMode 21617 53 .ordinary).unresolved = 0 :=\n"
    body += f"  {NAMESPACE}.closed\n\n"
    body += f"end {ORIGINAL_NAMESPACE}\n"
    write("Final", body)

    manifest = {
        "status": "GENERATED_UNVERIFIED",
        "session_id": SESSION,
        "original_manifest_index": 762,
        "original_position": 716,
        "original_source_commit": "61fa3e91347285df3e135ed9ecc204f34b9a0f56",
        "original_source_git_blob": "17e5c8ce96f79e6a8e26edb5f9332c29c218d9c0",
        "original_source_sha256": "d769a4a341d36e6afdf935264dc962904ddfa2a4e194e921dfbfd778275512f7",
        "cursor_json": binding(raw),
        "encoded_actions": len(digits),
        "encoded_action_counts": {str(d): digits.count(d) for d in sorted(set(digits))},
        "segment_fuel": FUEL,
        "segments": count,
        "action_fuel_upper_bound": FUEL * count,
        "pending_counts": [len(c[0]) for c in cursors],
        "files": [{k: v for k, v in item.items() if k != "content"} for item in files],
    }
    (root / "row762-generated-manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")
    export = {"status": "GENERATED_UNVERIFIED", "manifest": manifest,
              "cursor_json_original_text": raw.decode("utf-8"), "files": files}
    (root / "row762-generated-texts.json").write_text(json.dumps(export, ensure_ascii=False) + "\n")
    print(json.dumps({k: v for k, v in manifest.items() if k != "files"}, indent=2))
    print(f"Generated {len(files)} candidate Lean modules in {out}; no Lean acceptance is inferred.")


if __name__ == "__main__":
    main()
