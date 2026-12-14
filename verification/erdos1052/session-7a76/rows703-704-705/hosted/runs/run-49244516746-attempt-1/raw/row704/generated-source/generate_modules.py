#!/usr/bin/env python3
"""Emit complete-cursor proofs for only the exact pinned rows 703/704/705.

Serialization and proof assembly are adapted from the authenticated row607
emitter. Native trace values remain untrusted. Every complete transition is
proved by decide +kernel, and the original theorem triple is retained.
"""
from __future__ import annotations
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent
SESSION = "sess-20261214-0603-7a76"
LIMITS = "set_option maxRecDepth 100000\nset_option maxHeartbeats 30000000\n"


def require(ok, message):
    if not ok:
        raise ValueError(message)


def natural(n):
    require(type(n) is int and n >= 0, "Non-natural literal")
    return str(n)


def state(s):
    require(isinstance(s, dict) and set(s) == {"lower", "tags", "ratio"}, "Wrong state fields")
    require(isinstance(s["tags"], list) and isinstance(s["ratio"], list) and len(s["ratio"]) == 2,
            "Wrong state list/ratio")
    tags = ", ".join(map(natural, s["tags"]))
    ratio = ", ".join(map(natural, s["ratio"]))
    return f"⟨{natural(s['lower'])}, [{tags}], ⟨{ratio}⟩⟩"


def cursor(c):
    require(isinstance(c, list) and len(c) == 2 and isinstance(c[0], list), "Wrong complete cursor")
    items = []
    for item in c[0]:
        require(isinstance(item, list) and len(item) == 2, "Wrong pending item")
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


def validate_trace(spec, data):
    row = spec["row"]
    require(row in {703, 704, 705}, "Unowned row")
    require(data["session_id"] == SESSION, "Wrong session")
    require((data["row"], data["w"], data["e"], data["mode"], data["position"]) ==
            (row, spec["w"], 53, spec["mode"], spec["position"]), "Wrong row identity")
    packed = int(spec["packed"], 16)
    require(data["packed"] == packed, "Changed original packed certificate")
    cutoff = 2 ** (packed % 128)
    require(cutoff == data["cutoff"] == int(spec["cutoff"]) and
            packed % 128 == spec["cutoff_exponent"], "Changed original cutoff")
    code, digits = expand(packed >> 7)
    require(len(digits) == data["encoded_actions"] == spec["encoded_actions"], "Wrong encoded count")
    require({str(d): digits.count(d) for d in [0, 1, 8]} == spec["encoded_action_counts"],
            "Encoded action histogram differs")
    require(data["segment_fuel_bound"] == 16 and data["generation_action_cap"] == 4096,
            "Changed generation bounds")
    fuels = data["segment_fuels"]
    require(isinstance(fuels, list) and 1 <= len(fuels) <= 256, "Wrong segment inventory")
    require(all(type(f) is int and 1 <= f <= 16 for f in fuels), "Invalid segment consumption")
    require(all(f == 16 for f in fuels[:-1]), "Unexpected nonfinal partial segment")
    actual = sum(fuels)
    require(data["actions"] == data["actual_actions"] == actual and len(digits) <= actual <= 4096,
            "Wrong actual consumption")
    require(data["zero_code_tail_actions"] == actual - len(digits), "Wrong implicit-zero tail count")
    prefixes = [0]
    for fuel in fuels:
        prefixes.append(prefixes[-1] + fuel)
    require(data["prefix_actions"] == prefixes, "Wrong action prefixes")
    cursors = data["cursors"]
    require(len(cursors) == len(fuels) + 1, "Wrong full-cursor inventory")
    require(cursors[0] == [[[55, {"lower": 2048, "tags": [31, 223, 607], "ratio": [1, 1]}]], code],
            "Changed original initial frontier")
    require(cursors[-1] == [[], 0], "Not the actual terminal cursor")
    for i, c in enumerate(cursors):
        cursor(c)
        require(c[1] == code // (9 ** prefixes[i]), "Wrong remaining code")
        require(i == len(fuels) or len(c[0]) > 0, "Trace includes fuel after an empty frontier")
    probe = data["terminal_probe"]
    require(isinstance(probe, list) and len(probe) == fuels[-1] + 1, "Missing exact final-consumption probe")
    require(probe[0] == cursors[-2] and probe[-1] == cursors[-1], "Probe endpoints differ")
    for i, c in enumerate(probe):
        cursor(c)
        require(c[1] == probe[0][1] // (9 ** i), "Probe remaining code differs")
        require(i == fuels[-1] or len(c[0]) > 0, "Probe counted an action after termination")
    return {"encoded_actions": len(digits), "actual_actions": actual,
            "zero_code_tail_actions": actual - len(digits), "segments": len(fuels),
            "segment_fuels": fuels, "prefix_actions": prefixes, "initial_depth": 55,
            "cutoff_exponent": spec["cutoff_exponent"], "terminal": cursors[-1]}


def binding(path):
    data = path.read_bytes()
    return {"path": str(path.relative_to(ROOT)), "bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()}


def main():
    spec = json.loads((ROOT / "row-spec.json").read_text())
    row = spec["row"]
    data = json.loads((ROOT / f"row{row}-cursors.json").read_text())
    trace = validate_trace(spec, data)
    source = ROOT / "original" / (spec["original_module"] + ".lean")
    require(hashlib.sha256(source.read_bytes()).hexdigest() == spec["original_source_sha256"],
            "Original theorem source binding differs")
    packed, w, mode, position = spec["packed"], spec["w"], spec["mode"], spec["position"]
    cutoff = int(spec["cutoff"])
    namespace, module = spec["namespace"], spec["module"]
    require(namespace == f"E1052Session7a76.Row{row}" and module == "lemmas." + namespace,
            "Wrong owned module")
    out = ROOT / "lemmas" / "E1052Session7a76" / f"Row{row}"
    out.mkdir(parents=True, exist_ok=False)
    credit = f"""/-!
Exact original H3 row{row}: {mode}, base{w}, original position{position}.
Session: {SESSION}.
Original search and certificates retain the credits in PureNumericDefault.
Exact residual composition and adapter: f2f3. Literal segmentation: session7a76.
Full cursor data is untrusted; every transition is proved by decide +kernel.
Implicit zero actions remain part of the original decoder semantics.
-/
"""
    paths = []

    def write(name, body):
        path = out / (name + ".lean")
        path.write_text(body, encoding="utf-8")
        paths.append(path)

    body = "import lemmas.H3SegmentedF2f3.Adapter\n\n" + credit
    body += f"\nnamespace {namespace}\n\nopen WitegForest H3ResidualF2f3 H3SegmentedF2f3\n\n" + LIMITS + "\n"
    for i, c in enumerate(data["cursors"]):
        body += f"def cursor{i:02} : Cursor :=\n  {cursor(c)}\n\n"
    body += f"theorem initial : cursor00 =\n    ([(55, some ⟨2048, [31, 223, 607], Fraction.one⟩)],\n      WitegNumericInstructions.expand ({packed} >>> 7)) := by decide +kernel\n\n"
    body += f"theorem cutoff_exact : 2 ^ ({packed} % 128) = {cutoff} := by decide +kernel\n\n"
    body += f"def rowResidual (c : Cursor) : Option Nat :=\n  residual WitegSingleExceptions.filter\n    (WitegRawTerminals.valueAt (makeConfig {w} 53 .{mode}).tailCap\n      (WitegDyadicFast.fastTable {w} 53 {cutoff}))\n    (makeConfig {w} 53 .{mode}) c.1 c.2\n\nend {namespace}\n"
    write("Cursors", body)

    fuels = trace["segment_fuels"]
    for i, fuel in enumerate(fuels):
        body = f"import {module}.Cursors\n\n" + credit
        body += f"\nnamespace {namespace}\n\nopen H3SegmentedF2f3\n\n" + LIMITS + "\n"
        body += f"theorem segment{i:02} :\n    checkSegment WitegSingleExceptions.filter {w} 53 .{mode}\n      {cutoff} {fuel} cursor{i:02} cursor{i+1:02} = true := by decide +kernel\n\n"
        body += f"end {namespace}\n"
        write(f"Segment{i:02}", body)

    body = "".join(f"import {module}.Segment{i:02}\n" for i in range(len(fuels))) + "\n" + credit
    body += f"\nnamespace {namespace}\n\nopen WitegForest WitegNumericInstructions WitegRejectedCover\nopen H3ResidualF2f3 H3SegmentedF2f3\n\n" + LIMITS + "\n"
    body += "theorem residual_closed : rowResidual cursor00 = some 0 := by\n  calc\n"
    for i, fuel in enumerate(fuels):
        left = "rowResidual cursor00" if i == 0 else "_"
        body += f"    {left} = rowResidual cursor{i+1:02} :=\n      checkSegment_preserves_residual WitegSingleExceptions.filter {w} 53 .{mode}\n        {cutoff} {fuel} cursor{i:02} cursor{i+1:02} segment{i:02}\n"
    body += "    _ = some 0 := rfl\n\n"
    body += f"theorem position : {spec['rows_name']}[{position}]? = some {w} ∧\n    {spec['cells_name']}[{position}]? = some {packed} := by decide +kernel\n\n"
    body += f"theorem accepted : test .{mode} {w} {packed} = true := by\n  apply test_of_residual .{mode} {w} {packed}\n  · decide +kernel\n  · decide +kernel\n  · decide +kernel\n  · decide +kernel\n  · rw [cutoff_exact]\n    have h := residual_closed\n    rw [initial] at h\n    exact h\n\n"
    body += f"theorem closed : (searchMode {w} 53 .{mode}).unresolved = 0 :=\n  single _ _ _ accepted\n\nend {namespace}\n"
    write("Final", body)
    manifest = {"schema_version": 1, "session_id": SESSION, "row": row,
                "original_position": position, "original_source_sha256": spec["original_source_sha256"],
                **trace, "encoded_action_counts": spec["encoded_action_counts"],
                "actual_action_counts": {**spec["encoded_action_counts"],
                                         "0": spec["encoded_action_counts"]["0"] + trace["zero_code_tail_actions"]},
                "segment_fuel_bound": 16, "generation_action_cap": 4096,
                "pending_counts": [len(c[0]) for c in data["cursors"]],
                "files": [binding(path) for path in paths],
                "candidate_source_bytes": sum(path.stat().st_size for path in paths)}
    (ROOT / f"row{row}-generated-manifest.json").write_text(json.dumps(manifest, indent=2, sort_keys=True) + "\n")
    print(json.dumps({key: value for key, value in manifest.items() if key != "files"}, sort_keys=True), flush=True)


if __name__ == "__main__":
    main()
