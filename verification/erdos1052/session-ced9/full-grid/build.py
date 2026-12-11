"""Generate the exact residual H3 packet after authenticating prior coverage."""
from pathlib import Path
import argparse
import hashlib
import json
import re

SESSION = "sess-20261211-2240-ced9"
TARGET = "Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R2.H1.R1.H1.R1.H3"
FROZEN = "a79cd8ce002cbd6c952e536a0fa31ebb0be92ad586ae40a4ac2811f1bc4e3e1c"
PILOT_SOURCE = "9d109b1d5d65a1f7ad4c2bc257f318e04b9a959c"
PILOT_MANIFEST = "f21a6a4ee503441ee44d64fb9d55fdf07310a3482aa91fc5e5f3fb89cd9c1559"


def digest(data):
    return hashlib.sha256(data).hexdigest()


def read_json(path):
    return json.loads(path.read_text())


def authenticate_files(root, metadata):
    for name, value in metadata["files"].items():
        data = (root / name).read_bytes()
        assert len(data) == value["bytes"] and digest(data) == value["sha256"], name


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--root", type=Path, required=True)
    p.add_argument("--pilot-collection", type=Path, required=True)
    p.add_argument("--output-dir", type=Path, required=True)
    a = p.parse_args()
    root = a.root.resolve()
    packet = root / "lemmas/E1052H3Ced9/packet"
    data = (packet / "PureNumericDefault.lean").read_bytes()
    assert digest(data) == FROZEN
    text = data.decode()

    def array(name):
        found = re.findall(r"^def " + re.escape(name) + r"\s*:\s*List Nat\s*:=\s*\[([^]]*)\]", text, re.M)
        assert len(found) == 1, name
        return [int(x.strip(), 0) for x in found[0].split(",") if x.strip()]

    original = {}
    for mode, chunks, row_name, count in [
        ("ordinary", 22, "ordinaryRows", 849),
        ("sixHoles", 2, "sixHoleRows", 73),
    ]:
        ws = array(row_name)
        cs = sum((array(mode + str(i)) for i in range(chunks)), [])
        assert len(ws) == len(cs) == len(set(ws)) == count
        for index, (w, cell) in enumerate(zip(ws, cs)):
            original[mode, w] = {"mode": mode, "base": w, "original_index": index, "certificate": hex(cell)}

    excluded, bindings = {}, {}

    def exclude(mode, w, reason, theorem=None):
        key = mode, w
        assert key in original and key not in excluded, key
        excluded[key] = {**original[key], "reason": reason, "theorem": theorem}

    historical_path = root / "verification/erdos1052/session-ced9/strategy/semantic-inventory-206.json"
    history = read_json(historical_path)
    bindings[str(historical_path.relative_to(root))] = digest(historical_path.read_bytes())
    old = [r for r in history["rows"] if r["exact"]]
    assert len(old) == 65 and all(r["mode"] == "ordinary" for r in old)
    for row in old:
        expected = original[row["mode"], row["w"]]
        assert expected["original_index"] == row["index"] and expected["certificate"] == row["cell"]
        exclude(row["mode"], row["w"], "Inherited exact 65-row closure, independently authenticated in session-da78/h3-linked.")
    exclude("ordinary", 11621, "Inherited e6b4 exact cell, included in the authenticated 657-module closure.", "Packed11621")
    exclude("sixHoles", 14449, "Inherited e6b4 exact cell, included in the authenticated 657-module closure.", "Packed14449")

    one_path = root / "verification/erdos1052/session-ced9/computation/row4297-complete.json"
    one = read_json(one_path)
    authenticate_files(root, one)
    assert one["row"] == 4297 and one["ordinary_index"] == original["ordinary", 4297]["original_index"]
    bindings[str(one_path.relative_to(root))] = digest(one_path.read_bytes())
    exclude("ordinary", 4297, "New exact test compiled and independently kernel-replayed by this session.", "baseline4297")

    group_path = root / "verification/erdos1052/session-ced9/grouped/coverage.json"
    group = read_json(group_path)
    authenticate_files(root, group)
    assert group["original_source_sha256"] == FROZEN
    assert sorted(r["w"] for r in group["rows"]) == [12097, 12721, 16229, 18401, 19289, 20021, 23173, 23669]
    bindings[str(group_path.relative_to(root))] = digest(group_path.read_bytes())
    for row in group["rows"]:
        expected = original[row["mode"], row["w"]]
        assert expected["original_index"] == row["index"] and expected["certificate"] == row["cell"]
        exclude(row["mode"], row["w"], "New grouped exact verification and independently checked per-row extraction.", row["theorem"])

    pilot = read_json(a.pilot_collection)
    assert pilot["source_commit"] == PILOT_SOURCE and pilot["manifest_sha256"] == PILOT_MANIFEST
    assert pilot["mode"] == "pilot" and pilot["provenance"] == "hosted-pinned-release"
    assert pilot["authenticated_indices"] == [0, 1, 2, 3] and not pilot["failures"]
    assert pilot["complete_for_requested_scope"] and pilot["all_packet_cells_authenticated"]
    assert pilot["stock_verdict"] is None and pilot["whole_H3_proved"] is False
    bindings["pilot_collection"] = digest(a.pilot_collection.read_bytes())
    pilot_manifest = read_json(packet / "manifest.json")
    assert digest((packet / "manifest.json").read_bytes()) == PILOT_MANIFEST
    for row in pilot_manifest["rows"]:
        expected = original[row["mode"], row["base"]]
        assert all(expected[k] == row[k] for k in expected)
        exclude(row["mode"], row["base"], "Authenticated four-row hosted pilot 48894936373.", row["theorem"])

    remaining = [row for key, row in original.items() if key not in excluded]
    remaining.sort(key=lambda r: (int(r["certificate"], 16).bit_length(), r["mode"], r["base"]))
    counts = {mode: sum(r["mode"] == mode for r in remaining) for mode in ["ordinary", "sixHoles"]}
    assert len(excluded) == 80 and counts == {"ordinary": 772, "sixHoles": 70}
    a.output_dir.mkdir(parents=True, exist_ok=True)
    assert not list(a.output_dir.glob("Cell*.lean")), "Use a new clean output directory."
    (a.output_dir / "PureNumericDefault.lean").write_bytes(data)
    modules = [{"module": "PureNumericDefault", "path": "PureNumericDefault.lean", "sha256": FROZEN,
                "imports": re.findall(r"^import ([A-Za-z0-9_.]+)$", text, re.M)}]
    for row in remaining:
        mode, w, index, cell = row["mode"], row["base"], row["original_index"], row["certificate"]
        name = ("Ordinary" if mode == "ordinary" else "SixHoles") + str(w)
        module, namespace = "Cell" + name, "E1052H3Ced9.Remaining." + name
        ws = "ordinaryRows" if mode == "ordinary" else "sixHoleRows"
        cs = "ordinaryCells" if mode == "ordinary" else "sixHolesCells"
        source = f"""import PureNumericDefault

namespace {namespace}
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : {ws}[{index}]? = some {w} ∧
    {cs}[{index}]? = some {cell} := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .{mode} {w} {cell} = true := by decide +kernel

theorem closed : (searchMode {w} 53 .{mode}).unresolved = 0 :=
  single _ _ _ accepted

end {namespace}
""".encode()
        (a.output_dir / (module + ".lean")).write_bytes(source)
        modules.append({"module": module, "path": module + ".lean", "sha256": digest(source), "imports": ["PureNumericDefault"]})
        row.update(id=f"{mode}-{index}-{w}", module=module, theorem=namespace + ".accepted",
                   semantic_theorem=namespace + ".closed", position_theorem=namespace + ".position")
    exclusions = {"session_id": SESSION, "original_count": 922, "excluded_count": len(excluded),
                  "remaining_counts": counts, "bindings": bindings, "excluded": list(excluded.values())}
    exclusion_data = (json.dumps(exclusions, indent=2) + "\n").encode()
    (a.output_dir / "exclusions.json").write_bytes(exclusion_data)
    manifest = {"schema_version": 1, "session_id": SESSION, "target": TARGET,
                "scope": "842 residual exact-test candidates. No acceptance inferred before separate compiler and kernel receipts.",
                "original_source_sha256": FROZEN, "original_rows": {"ordinary": 849, "sixHoles": 73},
                "exclusions_sha256": digest(exclusion_data), "ordering": "ascending packed certificate bit length, mode, base",
                "modules": modules, "rows": remaining}
    manifest_data = (json.dumps(manifest, indent=2) + "\n").encode()
    (a.output_dir / "manifest.json").write_bytes(manifest_data)
    print(json.dumps({"rows": len(remaining), "counts": counts, "modules": len(modules),
                      "manifest_sha256": digest(manifest_data), "exclusions_sha256": digest(exclusion_data),
                      "max_rows_per_shard": (len(remaining) + 23) // 24}))


if __name__ == "__main__":
    main()
