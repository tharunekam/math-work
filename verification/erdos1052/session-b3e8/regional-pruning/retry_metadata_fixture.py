#!/usr/bin/env python3
"""Repeat only the metadata command after the one-line classic-import repair."""
import hashlib
import importlib.util
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
OLD = HERE / "metadata-fixture/attempt-01"
OUT = HERE / "metadata-fixture/attempt-02"
PROJECT = OUT / "project"
SDK = ROOT / "toolchain/lean-4.33.1-linux"
RECORDER = ROOT / "h3-work/rows719-724-b3e8/baseline/verify.py"


def binding(data):
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()}


def main():
    assert not OUT.exists()
    PROJECT.mkdir(parents=True)
    old_manifest = json.loads((OLD / "source-bindings.json").read_text())
    old_commands = json.loads((OLD / "commands.json").read_text())
    assert len(old_commands) == 8 and all(c["exit_code"] == 0 for c in old_commands[:7])
    assert old_commands[7]["exit_code"] == 1
    old_error = (OLD / old_commands[7]["stdout"]["path"]).read_text()
    assert "cannot use `import all` without `module`" in old_error
    source = (HERE / "FullRegionalDependenciesB3e8.lean").read_text()
    assert binding(source.encode())["git_blob"] == "b628ff1623afa04423f30f7127146dfc520eeced"
    fixture = source
    for old, new in sorted(old_manifest["substitutions"].items(), key=lambda p: -len(p[0])):
        fixture = fixture.replace(old, new)
    original_fixture = (OLD / "project/FixtureCollectorB3e8.lean").read_text()
    assert fixture == original_fixture.replace("import all FixtureGuardB3e8\n", "import FixtureGuardB3e8\n", 1)
    (PROJECT / "FixtureCollectorB3e8.lean").write_text(fixture)
    reused = {}
    for module in ["FixtureExternalB3e8", "FixtureDefsB3e8", "FixtureGuardB3e8"]:
        for suffix in [".lean", ".olean"]:
            p = OLD / "project" / (module + suffix)
            reused[str(p)] = binding(p.read_bytes())
        assert reused[str(OLD / "project" / (module + ".lean"))] == old_manifest["sources"][module + ".lean"]
    spec = importlib.util.spec_from_file_location("retry_fixture_recorder", RECORDER)
    recorder_module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = recorder_module
    spec.loader.exec_module(recorder_module)
    runtime = {rel: binding((SDK / rel).read_bytes()) for rel in recorder_module.BINARY_SHA256}
    for rel, expected in recorder_module.BINARY_SHA256.items():
        assert runtime[rel]["sha256"] == expected
    env = {"PATH": str(SDK / "bin") + ":/usr/bin:/bin", "LANG": "C.UTF-8",
           "LEAN_PATH": str(PROJECT) + ":" + str(OLD / "project"),
           "E1052_FULL_REGIONAL_GRAPH_OUTPUT": str(OUT / "fixture-full-graph.json")}
    (OUT / "source-bindings.json").write_text(json.dumps({
        "production_collector": binding(source.encode()), "fixture_collector": binding(fixture.encode()),
        "only_source_change": "classic import: remove the unsupported all token",
        "prior_failure_preserved": str(OLD), "reused_strictly_compiled_and_replayed_fixture_files": reused,
        "runtime": runtime, "recorder": binding(RECORDER.read_bytes()), "real_leaf_compiled": False,
    }, indent=2, sort_keys=True) + "\n")
    recorder = recorder_module.Recorder(OUT, PROJECT, env, 3500)
    result = {"schema": "e1052-metadata-only-fixture-result-v1", "session_id": "sess-20261214-0606-b3e8",
              "status": "RUNNING_FIXTURE_ONLY", "real_leaf_compiled": False,
              "real_leaf_graph_accepted": False, "pruning_accepted": False, "full_H3_proof": False}
    try:
        recorder.run("collect-full-fixture-graph",
            ["lean", "--trust=0", "-M3500", "-j1", "-DElab.async=false", "-DwarningAsError=true",
             "--json", "FixtureCollectorB3e8.lean"], 45)
        raw = (OUT / "fixture-full-graph.json").read_bytes()
        graph = json.loads(raw)
        assert graph["complete"] is True and graph["missing_constants"] == []
        assert graph["namespace_filter_applied"] is False
        nodes = {n["name"]: n for n in graph["nodes"]}
        assert len(nodes) == graph["constant_count"]
        pub = set(graph["publication_reachable"])
        assert any(n.startswith("_private.") and n.endswith(".hidden") for n in pub)
        assert "ForeignDependencyB3e8.bridge" in pub
        assert "DependencyFixtureB3e8.Tree.node" in pub
        assert any(n["kind"] == "recursor" and n["kernel_structural_dependencies"]
                   for name, n in nodes.items() if name in pub)
        assert "DependencyFixtureB3e8.sourceOnlyUnused" in graph["source_declarations"]
        assert "DependencyFixtureB3e8.sourceOnlyUnused" not in pub
        for n in nodes.values():
            for field in ["type_dependencies", "value_dependencies", "kernel_structural_dependencies",
                          "source_mutual_group_dependencies"]:
                assert set(n[field]) <= nodes.keys()
        result.update(status="METADATA_FIXTURE_PASSED_ONLY", graph=binding(raw), graph_constants=len(nodes),
                      private_cross_module_dependency_observed=True, inductive_and_recursor_observed=True,
                      unused_source_declaration_observed=True)
    except BaseException as exc:
        result.update(status="METADATA_FIXTURE_FAILED_ONLY", error=repr(exc))
        raise
    finally:
        assert all(binding(Path(p).read_bytes()) == b for p, b in reused.items())
        (OUT / "result.json").write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
        print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
