#!/usr/bin/env python3
"""Local source/transport checks only; never invokes Lean or GitHub Actions."""

import ast
import contextlib
import hashlib
import io
import json
import re
import runpy
import shutil
import tempfile
from pathlib import Path


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
BASE = ROOT / "h3-work/prefix-actual-review-b3e8/base/text"
MANIFEST = json.loads((HERE / "gate-manifest.json").read_text())
CHECKS = []


def need(condition, name):
    if not condition:
        raise RuntimeError(name)
    CHECKS.append(name)


def binding(path):
    data = Path(path).read_bytes()
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()}


def functions(source):
    return {node.name: ast.get_source_segment(source, node)
            for node in ast.parse(source).body if isinstance(node, ast.FunctionDef)}


def main():
    for path in HERE.glob("*.py"):
        ast.parse(path.read_text(), filename=str(path))
        CHECKS.append("Python AST: " + path.name)
    for name, expected in MANIFEST["package_files"].items():
        need(binding(HERE / name) == expected, "manifest immutable binding: " + name)
    need(binding(HERE / "workflow.yml")["sha256"] == MANIFEST["workflow_sha256"],
         "manifest workflow hash")
    need(binding(HERE / "H3ConditionalSuffixB3e8.lean")["git_blob"] ==
         "b352d97aa02d75ed5c4022551438035499c3a7bb", "exact accepted prefix")
    need(binding(HERE / "RegionBridgeB3e8.lean")["git_blob"] ==
         "610f58cae0e82af432fadf4b4262845656d07f88", "exact frozen regional source")
    before, after = functions((BASE / "check.py").read_text()), functions((HERE / "check.py").read_text())
    derivation = json.loads((HERE / "derivation-review.json").read_text())
    for name in derivation["unchanged_functions"]:
        need(before[name] == after[name], "accepted control byte identity: " + name)
    old_loop = before["check"].split("    for module in COMPILE_ORDER:\n", 1)[1].split("    need(len(audits)", 1)[0]
    new_loop = after["check"].split("    for module in COMPILE_ORDER:\n", 1)[1].split("    need(len(audits)", 1)[0]
    need(old_loop == new_loop, "exact accepted compile/kernel/audit loop")
    builder = runpy.run_path(str(HERE / "build_guard.py"), run_name="regional_source_review")
    canonical = (ROOT / "h3-work/region-bridge-b3e8/canonical-parent.lean").read_bytes()
    bridge = (HERE / "RegionBridgeB3e8.lean").read_bytes()
    guard, report = builder["generate"](canonical, bridge)
    need(guard == (HERE / "RegionBridgeTypeGuardB3e8.lean").read_bytes(),
         "guard independently regenerated from exact canonical source")
    need(report == json.loads((HERE / "guard-source.json").read_text()), "canonical derivation manifest")
    for bad in [bridge.replace("region w → (Erdos1052".encode(), "True → (Erdos1052".encode(), 1),
                bridge.replace(b"theorem registered_in_of_local_rows", b"theorem changed_name", 1)]:
        failed = False
        try:
            builder["generate"](canonical, bad)
        except RuntimeError:
            failed = True
        need(failed, "fail closed on changed bridge body/declaration")
    for module in MANIFEST["compile_order"]:
        text = (HERE / (module + ".lean")).read_text()
        names = re.findall(r"(?m)^#print axioms (.+)$", text)
        need(names == MANIFEST["required_axiom_reports"][module], "source audit names: " + module)
        need(not re.search(r"\b(?:sorry|admit|sorryAx|native_decide|unsafe|axiom)\b", text),
             "no forbidden source escapes: " + module)
    need(sum(map(len, MANIFEST["required_axiom_reports"].values())) == 16, "all16 named reports required")
    try:
        import yaml
    except ImportError:
        CHECKS.append("PyYAML unavailable; literal workflow path checks used")
    else:
        workflow = yaml.safe_load((HERE / "workflow.yml").read_text())
        on = workflow.get("on", workflow.get(True))
        need(set(on) == {"push"}, "push-only isolated workflow")
        need(on["push"]["branches"] == [MANIFEST["branch"]], "exact shared branch trigger")
        want = {MANIFEST["workflow_path"], MANIFEST["package_path"] + "/gate-manifest.json"}
        want |= {MANIFEST["package_path"] + "/" + name for name in MANIFEST["package_files"]}
        need(set(on["push"]["paths"]) == want, "triggers only owned gate sources")
        need(workflow["permissions"] == {"contents": "read"}, "read-only workflow permission")
        steps = workflow["jobs"]["regional-bridge"]["steps"]
        uses = [s["uses"] for s in steps if "uses" in s]
        need(all(s in {"actions/checkout@11d5960a326750d5838078e36cf38b85af677262",
                       "actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02"}
                 for s in uses), "all external actions immutable")
        need([s["with"]["ref"] for s in steps if s.get("with", {}).get("path") == "verified-prefix"] ==
             [MANIFEST["verified_prefix_commit"]], "immutable accepted prefix checkout")
    namespace = {"__file__": str(HERE / "check.py"), "__name__": "regional_transport_fixture"}
    exec(compile((HERE / "check.py").read_text(), str(HERE / "check.py"), "exec"), namespace)
    with tempfile.TemporaryDirectory(prefix="transport-fixture-", dir=HERE) as folder:
        result = Path(folder).resolve()
        modules = result / "modules"
        modules.mkdir()
        namespace["RESULT"], namespace["MODULES"] = result, modules
        (result / "status.json").write_text('{"status":"TRANSPORT_FIXTURE_ONLY","full_H3_proof":false}\n')
        (modules / "Example.lean").write_text("/- Unicode byte roundtrip: ∀ w, w = w. -/\n")
        (result / "canonical-parent.lean").write_bytes(canonical)
        canonical_dir = result / "canonical-sources"
        canonical_dir.mkdir()
        (canonical_dir / "Canonical.lean").write_bytes(canonical)
        streams = {}
        for field, data in [("stdout", b"fixture stdout\n"), ("stderr", b""), ("resources", b"fixture resources\n")]:
            path = result / ("fixture." + field)
            path.write_bytes(data)
            streams[field] = namespace["record"](path)
        (result / "commands.json").write_text(json.dumps([{"name": "FIXTURE_NOT_A_COMMAND", **streams}]) + "\n")
        output = io.StringIO()
        with contextlib.redirect_stdout(output):
            namespace["collect"]()
        lines = output.getvalue().splitlines()
        index_prefix = "H3_REGION_BRIDGE_EVIDENCE_INDEX_JSON="
        chunk_prefix = "H3_REGION_BRIDGE_EVIDENCE_CHUNK_JSON="
        need(lines[0].startswith(index_prefix), "regional evidence index marker")
        index = json.loads(lines[0][len(index_prefix):])
        parts = [json.loads(x[len(chunk_prefix):]) for x in lines[1:] if x.startswith(chunk_prefix)]
        need(len(parts) == index["part_count"], "all fixture evidence chunks")
        raw = b""
        for i, part in enumerate(parts):
            data = part["data"].encode("ascii")
            need(part["part_index"] == i and part["start_byte"] == len(raw), "ordered contiguous evidence chunk")
            need(len(data) == part["chunk_bytes"] and hashlib.sha256(data).hexdigest() == part["chunk_sha256"],
                 "exact chunk bytes and hash")
            raw += data
        need(len(raw) == index["envelope_bytes"] and hashlib.sha256(raw).hexdigest() == index["envelope_sha256"],
             "complete fixture envelope bytes and hash")
        payload = json.loads(raw)
        metadata = json.loads(payload["evidence-transport.json"])
        need(metadata["validated_command_streams"] == 3, "all fixture stream hashes checked")
        for name, value in metadata["files"].items():
            data = payload[name].encode("utf-8")
            need(len(data) == value["bytes"] and hashlib.sha256(data).hexdigest() == value["sha256"],
                 "exact transported text: " + name)
        need("modules/Example.lean" in payload and "canonical-sources/Canonical.lean" in payload,
             "nested proof and canonical source transport")
        (result / "fixture.stdout").write_bytes(b"tampered\n")
        failed = False
        try:
            with contextlib.redirect_stdout(io.StringIO()):
                namespace["collect"]()
        except RuntimeError as error:
            failed = "recorded stream bytes changed" in str(error)
        need(failed, "transport fails closed on changed recorded bytes")
    report = {"schema": "e1052-region-bridge-gate-local-source-review-v1",
              "status": "STATIC_AND_TRANSPORT_FIXTURE_CHECKS_PASSED",
              "session_id": "sess-20261214-0606-b3e8", "checks": CHECKS, "check_count": len(CHECKS),
              "driver": binding(HERE / "check.py"), "guard": binding(HERE / "RegionBridgeTypeGuardB3e8.lean"),
              "new_Lean_execution": False, "workflow_launched": False, "Git_refs_changed": False,
              "concrete_row_closures_supplied": 0, "full_H3_proof": False, "stock_verdict": None}
    (HERE / "local-review.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(json.dumps({"status": report["status"], "check_count": len(CHECKS)}, indent=2))


if __name__ == "__main__":
    main()
