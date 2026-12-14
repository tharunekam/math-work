#!/usr/bin/env python3
"""Read-only static checks for the inactive row726 control/source packet."""
from __future__ import annotations
import ast
import hashlib
import importlib.util
import json
from pathlib import Path
import re
import sys
import yaml

GATE = Path(__file__).resolve().parent.parent
STAGE = GATE.parents[4]
ROOT = STAGE.parent
SOURCE_CHECKPOINT = "9ca23ca3d1727737c81a06f39f27e8fea1d185b9"


def digest(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}


def module(path, name):
    spec = importlib.util.spec_from_file_location(name, path)
    obj = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(obj)
    return obj


def main():
    gate = GATE
    manifest = json.loads((gate / "manifest.json").read_text())
    launch = json.loads((gate / "launch.json").read_text())
    packet_path = "verification/erdos1052/session-9a73/row726/source-packet.json"
    packet_raw = (STAGE / packet_path).read_bytes()
    packet = json.loads(packet_raw)
    v = module(gate / "verify.py", "row726_static_only")
    baseline = module(ROOT / "baseline/verify.py", "row721_static_only")
    assert v.POLICY == baseline.POLICY and v.BINARIES == baseline.BINARIES
    assert v.FOUNDATION == baseline.FOUNDATION and v.ALLOWED == baseline.ALLOWED
    assert v.INSTALL_SHA == baseline.INSTALL_SHA
    assert (gate / "install-lean.sh").read_bytes() == (ROOT / "baseline/install-lean.sh").read_bytes()
    assert launch["enabled"] is False and launch["mode"] == "full"
    assert launch["session_id"] == "sess-20261214-0603-a4gm"
    assert manifest["claim_commit"] == "bf275fa7849e1b99ca7ad9ace4e0ca64684c6232"
    assert manifest["source_checkpoint"] == SOURCE_CHECKPOINT
    assert manifest["source_provenance"] == {
        "session_id": "sess-20261214-0600-9a73",
        "claim_commit": "1c7d5320e58b28e03e4db80deb68a2ffb5b50080",
        "scope": "h3_row726_ordinary16693_compact_9a73",
        "checkpoint": SOURCE_CHECKPOINT}
    assert packet["session_id"] == manifest["source_provenance"]["session_id"]
    assert packet["claim_commit"] == manifest["source_provenance"]["claim_commit"]
    assert hashlib.sha256(packet_raw).hexdigest() == "0f9970d1f4d4a0fab8f1e38cd3b0ff78fff137a9d8501e30cb9231dfe47874a6"
    stage, sources, flat = v.selection(manifest)
    items = manifest["inputs"] + manifest["original_segments"] + sources
    raw = {x["repo_path"]: (STAGE / x["repo_path"]).read_bytes() for x in items}
    assert len(raw) == 41
    _, checked, facts, _ = v.validate_source_bytes(manifest, raw)
    assert [x["module"] for x in checked] == packet["selected_module_order"]
    assert len(checked) == 12 and sum(x["bytes"] for x in checked) == 404535
    assert len(flat) == 27 and flat == list(range(27))
    assert [x["fuel"] for x in manifest["original_segments"]] == [32] * 26 + [29]
    assert sum(x["fuel"] for x in manifest["original_segments"]) == 861
    assert packet["target"]["encoded_actions"] == 858
    assert packet["target"]["trailing_zero_actions"] == 3
    assert packet["trace"]["terminal_code"] == packet["trace"]["terminal_pending"] == 0
    assert packet["trace"]["proof_status"] == "untrusted_diagnostic_only"
    audits = [name for x in checked for name in x.get("axiom_targets", [])]
    assert len(audits) == 82 and len(set(audits)) == 68
    assert len(stage["literal_audit"]["axiom_targets"]) == 14
    assert len(stage["named_audit"]["axiom_targets"]) == 68

    pure = raw["verification/erdos1052/session-9a73/row692/inputs/PureNumericDefault.lean"].decode()
    rows_match = re.search(r"def ordinaryRows : List Nat := \[([\s\S]*?)\]", pure)
    assert rows_match
    rows = [int(x.strip()) for x in rows_match.group(1).split(",") if x.strip()]
    names_match = re.search(r"(?m)^def ordinaryCells := ([^\n]+)", pure)
    assert names_match
    names = names_match.group(1).split(" ++ ")
    cells = []
    for name in names:
        match = re.search(r"def " + re.escape(name) + r" : List Nat := \[([\s\S]*?)\]", pure)
        assert match
        cells.extend(int(x.strip(), 0) for x in match.group(1).split(",") if x.strip())
    assert len(rows) == len(cells) == 849
    assert rows[518] == 16693
    assert cells[518] == int(packet["target"]["certificate"], 16)
    assert cells[518] % 128 == 45
    header = raw[manifest["original_header"]["repo_path"]].decode()
    assert digest(header.encode()) == {
        "bytes": 1210,
        "sha256": "39caeea7050c2fb055eb770e6212bd61e5efa285929410ddf04915c4085c1056",
        "git_blob": "a3ef281d1ea60792df907bd80e79fbf09f0dfc25"}
    assert header.count(packet["target"]["certificate"]) == 2
    checkpoint_text = raw[packet["checkpoints"]["repo_path"]].decode()
    path_names = re.findall(r"(?m)^def (path\d{3}) :", checkpoint_text)
    assert path_names == ["path%03d" % i for i in range(28)]
    assert "def path000 : Option E1052Session9a73.Path := some []" in checkpoint_text
    assert "def path027 : Option E1052Session9a73.Path := none" in checkpoint_text
    assert "def initialCode : Nat := WitegNumericInstructions.expand (cell >>> 7)" in checkpoint_text
    assert "def codeAt (n : Nat) : Nat := initialCode / 9 ^ n" in checkpoint_text
    assert "(55, some ⟨2048, [31, 223, 607], WitegForest.Fraction.one⟩)" in checkpoint_text
    final_text = raw[packet["final"]["repo_path"]].decode()
    chain_names = re.findall(r":= (transition\d{3})", final_text)
    assert chain_names == ["transition%03d" % i for i in range(27)]
    assert "theorem terminal_code : codeAt 861 = 0 := by decide +kernel" in final_text

    syntax = {}
    for name in ("verify.py", "export.py", "build-manifest.py", "adapt-controls.py"):
        text = (gate / name).read_text()
        ast.parse(text, filename=name)
        syntax[name] = "parsed"
    wf = yaml.load((gate / "prepared-workflow.yml").read_text(), Loader=yaml.BaseLoader)
    assert wf["on"]["push"]["branches"] == ["swarm/problem-Erdos1052.erdos_1052"]
    assert wf["on"]["push"]["paths"] == [
        ".github/workflows/e1052-row726-a4gm-compact.yml",
        "verification/erdos1052/session-a4gm/row726/compact-gate/launch.json"]
    assert wf["permissions"] == {"contents": "read", "actions": "read"}
    assert wf["concurrency"]["cancel-in-progress"] == "false"
    assert wf["jobs"]["verify"]["timeout-minutes"] == "60"
    assert (STAGE / v.WORKFLOW).read_bytes() == (gate / "prepared-workflow.yml").read_bytes()
    for name, pin in launch["pins"].items():
        assert hashlib.sha256((gate / name).read_bytes()).hexdigest() == pin
    syntax["prepared-workflow.yml"] = "parsed_and_inactive_branch_scoped"

    def nodes(path):
        tree = ast.parse(path.read_text())
        return {x.name: ast.dump(x, include_attributes=False)
                for x in tree.body if isinstance(x, (ast.FunctionDef, ast.ClassDef))}
    old, new = nodes(ROOT / "baseline/verify.py"), nodes(gate / "verify.py")
    assert set(old) == set(new)
    changed = sorted(k for k in old if old[k] != new[k])
    assert changed == ["Recorder", "main", "selection", "validate_source_bytes"]
    unchanged = sorted(set(old) - set(changed))
    specification = json.loads((gate / "adaptation-spec.json").read_text())
    reproducer = module(gate / "adapt-controls.py", "row726_reproducer_static")
    inverse = {}
    for name, item in specification["files"].items():
        base = (ROOT / "baseline" / name).read_text()
        new_text = (gate / name).read_text()
        assert reproducer.transform(base, item["changes"]) == new_text
        assert reproducer.transform(new_text, item["changes"], inverse=True) == base
        inverse[name] = True
    for item in items:
        assert digest((STAGE / item["repo_path"]).read_bytes()) == {
            k: item[k] for k in ("bytes", "sha256", "git_blob")}
    report = {
        "schema_version": 1, "session_id": v.SESSION, "claim_commit": v.CLAIM,
        "status": "STATIC_SOURCE_CONTROL_REVIEW_PASS", "proof_executed": False,
        "source_checkpoint": SOURCE_CHECKPOINT, "source_provenance": manifest["source_provenance"],
        "source_packet": digest(packet_raw), "original_source_commit": v.ORIGINAL_SOURCE_COMMIT,
        "original_header": manifest["original_header"], "unique_bound_source_files": len(raw),
        "bound_source_bytes": sum(len(x) for x in raw.values()),
        "selected_module_order": [x["module"] for x in checked],
        "selected_source_bytes": 404535, "expected_recorded_commands": 26,
        "segment_fuels": [32] * 26 + [29], "total_actions": 861,
        "encoded_actions": 858, "trailing_zero_actions": 3,
        "checkpoint_count": len(path_names), "named_unique": 68, "named_occurrences": 82,
        "ordinary_table_entries": len(rows), "original_table_position_exact": True,
        "source_inventory": [{"path": path, **digest(data)} for path, data in sorted(raw.items())],
        "syntax": syntax, "python_version": sys.version, "yaml_version": yaml.__version__,
        "unchanged_core_ast_nodes": unchanged, "parameter_label_ast_nodes": changed,
        "exact_inverse": inverse, "resource_policy": v.POLICY,
        "installer_byte_identical": True, "launch_enabled": launch["enabled"],
        "source_preservation": "All41 exact original source/input files unchanged"}
    (gate / "preflight/static-review.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(json.dumps({k: report[k] for k in ("status", "proof_executed", "unique_bound_source_files",
        "selected_source_bytes", "expected_recorded_commands", "total_actions", "named_unique",
        "named_occurrences", "parameter_label_ast_nodes", "launch_enabled")}, indent=2))


if __name__ == "__main__":
    main()
