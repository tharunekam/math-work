#!/usr/bin/env python3
"""Bounded, isolated Lean4.33.1 metadata fixture authorized by the parent.

Only module/target names in the production collector are substituted. No real
regional leaf is compiled and no actual-leaf dependency result is produced.
"""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
OUT = HERE / "metadata-fixture/attempt-01"
PROJECT = OUT / "project"
SDK = ROOT / "toolchain/lean-4.33.1-linux"
RECORDER = ROOT / "h3-work/rows719-724-b3e8/baseline/verify.py"


def digest(data):
    return hashlib.sha256(data).hexdigest()


def binding(data):
    return {"bytes": len(data), "sha256": digest(data),
            "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()}


def main():
    assert not OUT.exists(), "never overwrite an earlier fixture receipt"
    PROJECT.mkdir(parents=True)
    assert binding(RECORDER.read_bytes())["git_blob"] == "c9f4217694fffe739d449530ba513a704cc8c6be"
    spec = importlib.util.spec_from_file_location("fixture_recorder", RECORDER)
    recorder_module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = recorder_module
    spec.loader.exec_module(recorder_module)
    for rel, expected in recorder_module.BINARY_SHA256.items():
        assert digest((SDK / rel).read_bytes()) == expected, "pinned runtime binary"
    production = (HERE / "FullRegionalDependenciesB3e8.lean").read_text()
    assert binding(production.encode())["git_blob"] == "2e2a974844192a16693ff7e73e110dc04be297fe"
    declarations = re.findall(r"`([A-Za-z_][A-Za-z_0-9.]*)", production)
    original_public = declarations[:2]
    original_retained = declarations[2:-2]
    original_modules = declarations[-2:]
    assert len(original_public) == 2 and len(original_retained) == 27 and original_modules == [
        "H3Region10321B3e8", "Region10321ContractB3e8"]
    substitutions = {
        original_public[0]: "DependencyFixtureB3e8.registered",
        original_public[1]: "DependencyFixtureGuardB3e8.exact_registered_contract",
        original_modules[0]: "FixtureDefsB3e8",
        original_modules[1]: "FixtureGuardB3e8",
    }
    for i, name in enumerate(original_retained):
        substitutions[name] = "DependencyFixtureB3e8.retained" + str(i).zfill(2)
    fixture_collector = production
    for old, new in sorted(substitutions.items(), key=lambda pair: -len(pair[0])):
        assert old in fixture_collector
        fixture_collector = fixture_collector.replace(old, new)
    restored = fixture_collector
    for old, new in sorted(substitutions.items(), key=lambda pair: -len(pair[1])):
        restored = restored.replace(new, old)
    assert restored == production, "collector changes are names/import modules only"
    external = """namespace ForeignDependencyB3e8
private def hidden : Nat := 3
def bridge : Nat := hidden
end ForeignDependencyB3e8
"""
    defs = """import FixtureExternalB3e8
namespace DependencyFixtureB3e8
inductive Tree where
  | leaf : Tree
  | node : Tree → Tree → Tree
def size : Tree → Nat
  | .leaf => 1
  | .node a b => size a + size b + 1
private def hidden : Nat := ForeignDependencyB3e8.bridge
def observed : Nat := hidden + size (.node .leaf .leaf)
theorem registered : observed = 6 := rfl
def sourceOnlyUnused : Nat := ForeignDependencyB3e8.bridge + 17
"""
    defs += "".join("theorem retained" + str(i).zfill(2) + " : True := True.intro\n" for i in range(27))
    defs += "end DependencyFixtureB3e8\n"
    guard = """import FixtureDefsB3e8
namespace DependencyFixtureGuardB3e8
theorem exact_registered_contract : DependencyFixtureB3e8.observed = 6 :=
  DependencyFixtureB3e8.registered
end DependencyFixtureGuardB3e8
"""
    files = {"FixtureExternalB3e8.lean": external, "FixtureDefsB3e8.lean": defs,
             "FixtureGuardB3e8.lean": guard, "FixtureCollectorB3e8.lean": fixture_collector}
    for name, source in files.items():
        (PROJECT / name).write_text(source)
    manifest = {"schema": "e1052-metadata-only-fixture-input-v1",
                "production_collector": binding(production.encode()),
                "substitutions": substitutions, "byte_inverse_to_production_collector": True,
                "sources": {name: binding(source.encode()) for name, source in files.items()},
                "runtime": {rel: binding((SDK / rel).read_bytes()) for rel in recorder_module.BINARY_SHA256},
                "recorder": binding(RECORDER.read_bytes()), "real_leaf_compiled": False}
    (OUT / "source-bindings.json").write_text(json.dumps(manifest, indent=2, sort_keys=True) + "\n")
    env = {"PATH": str(SDK / "bin") + ":/usr/bin:/bin", "LANG": "C.UTF-8", "LEAN_PATH": str(PROJECT),
           "E1052_FULL_REGIONAL_GRAPH_OUTPUT": str(OUT / "fixture-full-graph.json")}
    recorder = recorder_module.Recorder(OUT, PROJECT, env, 3500)
    result = {"schema": "e1052-metadata-only-fixture-result-v1", "session_id": "sess-20261214-0606-b3e8",
              "status": "RUNNING_FIXTURE_ONLY", "real_leaf_compiled": False,
              "real_leaf_graph_accepted": False, "pruning_accepted": False, "full_H3_proof": False}
    try:
        version = recorder.run("lean-version", ["lean", "--version"], 30)
        assert version["exit_code"] == 0
        for module in ["FixtureExternalB3e8", "FixtureDefsB3e8", "FixtureGuardB3e8"]:
            entry = recorder.run("compile-" + module,
                ["lean", "--trust=0", "-M3500", "-j1", "-DElab.async=false", "-DwarningAsError=true",
                 "--json", "-o", module + ".olean", module + ".lean"], 30)
            assert entry["exit_code"] == 0, "tiny fixture module compilation failed"
            entry = recorder.run("kernel-" + module, ["leanchecker", module], 30)
            assert entry["exit_code"] == 0, "tiny fixture module kernel replay failed"
        entry = recorder.run("collect-full-fixture-graph",
            ["lean", "--trust=0", "-M3500", "-j1", "-DElab.async=false", "-DwarningAsError=true",
             "--json", "FixtureCollectorB3e8.lean"], 45)
        assert entry["exit_code"] == 0, "metadata collector fixture failed"
        raw = (OUT / "fixture-full-graph.json").read_bytes()
        graph = json.loads(raw)
        assert graph["complete"] is True and graph["missing_constants"] == []
        assert graph["namespace_filter_applied"] is False
        assert set(graph["source_modules"]) == {"FixtureDefsB3e8", "FixtureGuardB3e8"}
        nodes = {n["name"]: n for n in graph["nodes"]}
        assert len(nodes) == graph["constant_count"]
        pub = set(graph["publication_reachable"])
        assert any(name.startswith("_private.") and name.endswith(".hidden") for name in pub)
        assert "ForeignDependencyB3e8.bridge" in pub
        assert "DependencyFixtureB3e8.Tree.node" in pub
        assert any(n["kind"] == "recursor" and n["kernel_structural_dependencies"]
                   for name, n in nodes.items() if name in pub)
        assert "DependencyFixtureB3e8.sourceOnlyUnused" in graph["source_declarations"]
        assert "DependencyFixtureB3e8.sourceOnlyUnused" not in pub
        for n in nodes.values():
            for field in ["type_dependencies", "value_dependencies", "kernel_structural_dependencies",
                          "source_mutual_group_dependencies"]:
                assert set(n[field]) <= nodes.keys(), "no omitted cross-namespace edge target"
        result.update(status="METADATA_FIXTURE_PASSED_ONLY", graph=binding(raw), graph_constants=len(nodes),
                      private_cross_module_dependency_observed=True, inductive_and_recursor_observed=True,
                      unused_source_declaration_observed=True)
    except BaseException as exc:
        result.update(status="METADATA_FIXTURE_FAILED_ONLY", error=repr(exc))
        raise
    finally:
        (OUT / "result.json").write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
        print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
