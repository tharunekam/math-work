#!/usr/bin/env python3
"""Full-plan and derivation rejection tests; no Lean or Git write is performed.

The synthetic raw-command fixture below tests rejection logic only. Its actual
materializer report is separately preserved; synthetic commands are never a
production proof, materialization, or accepted artifact receipt.
"""
import copy
import json
from pathlib import Path
import sys
import tempfile
import unittest

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import bundles as b

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[4]
PLAN = b.read_json(HERE / "plans/full-d1.json")


class FullPlanTests(unittest.TestCase):
    def test_complete_real_plan_and_all_requests(self):
        b.validate_plan(PLAN)
        for spec in PLAN["shards"]:
            path = REPO / spec["request"]["path"]
            b.require_binding(path, spec["request"])
            b.validate_request(PLAN, spec, b.read_json(path))
        spec = PLAN["assembly"]
        path = REPO / spec["request"]["path"]
        b.require_binding(path, spec["request"])
        b.validate_request(PLAN, spec, b.read_json(path), assembly=True)

    def test_missing_shard(self):
        p = copy.deepcopy(PLAN); p["shards"].pop()
        with self.assertRaises(ValueError): b.validate_plan(p)

    def test_duplicate_leaf_even_with_matching_export(self):
        p = copy.deepcopy(PLAN)
        p["shards"][1]["cell_ids"][0] = p["shards"][0]["cell_ids"][0]
        p["shards"][1]["exports"][13] = p["shards"][0]["exports"][13]
        with self.assertRaises(ValueError): b.validate_plan(p)

    def test_changed_shared_foundation(self):
        p = copy.deepcopy(PLAN); p["common_modules"][0] = "Mathlib"
        with self.assertRaises(ValueError): b.validate_plan(p)

    def test_missing_import(self):
        p = copy.deepcopy(PLAN); p["assembly"]["imported_modules"].pop()
        with self.assertRaises(ValueError): b.validate_plan(p)

    def test_missing_branch_or_result(self):
        for i in (1, 56, 57):
            p = copy.deepcopy(PLAN); p["assembly"]["new_modules"].pop(i)
            with self.subTest(index=i), self.assertRaises(ValueError): b.validate_plan(p)

    def test_changed_derived_identity(self):
        for key in ("source_commit", "source_tree", "source_base_commit"):
            p = copy.deepcopy(PLAN); p[key] = "0" * 40
            with self.subTest(key=key), self.assertRaises(ValueError): b.validate_plan(p)

    def test_changed_materializer_binding(self):
        p = copy.deepcopy(PLAN); p["source_materialization"]["materializer"]["sha256"] = "0" * 64
        with self.assertRaises(ValueError): b.validate_plan(p)

    def test_timeout_or_request_source_substitution(self):
        spec = PLAN["shards"][0]; original = b.read_json(REPO / spec["request"]["path"])
        for key, value in (("compile_timeout_seconds", 1801), ("kernel_timeout_seconds", 1801), ("source_commit", "0" * 40)):
            request = copy.deepcopy(original); request[key] = value
            with self.subTest(key=key), self.assertRaises(ValueError): b.validate_request(PLAN, spec, request)


class SourceFixtureTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory(prefix="synthetic-source-transport-test-", dir=HERE)
        self.root = Path(self.temp.name)
        self.plan = copy.deepcopy(PLAN)
        self.report = b.read_json(b.SOURCE_DIR / "local-materialization-9996.json")
        self.identity = {"run_id": "1", "run_attempt": "1", "control_commit": self.report["control_commit"],
                         "workspace": "/synthetic-source-transport-test"}
        self.save("plan.json", self.plan)
        for key, name in (("request", "request.json"), ("materializer", "materialize.py"), ("commit_payload", "commit-payload.txt")):
            b.copy_file(b.SOURCE_DIR / name, self.root, "control/" + name)
        workload = REPO / self.plan["workload"]["gzip"]["path"]
        b.copy_file(workload, self.root, "workload.json.gz")
        self.save("materialization.json", self.report)
        workspace = Path(self.identity["workspace"]); repo = workspace / "control"
        summary = {k:self.report[k] for k in ("status", "derived_tree", "derived_commit", "verified_source_members", "lean_compilation_performed")}
        self.commands = []
        self.command("frozen-workload", ["git", "show", self.plan["source_base_commit"] + ":" + self.plan["workload"]["gzip"]["path"]],
                     repo, 60, workload.read_bytes())
        self.command("materialize-exact-source", ["python3", "-I", str(repo / self.plan["source_materialization"]["materializer"]["path"]),
                     "--repository", str(repo), "--request", str(repo / self.plan["source_materialization"]["request"]["path"]),
                     "--output", str(workspace / "e128-source/materialization.json"), "--write"], workspace, 300,
                     (json.dumps(summary) + "\n").encode())
        self.save("commands.json", self.commands)
        self.refresh_result()

    def tearDown(self):
        self.temp.cleanup()

    def save(self, name, value):
        path = self.root / name; path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes((json.dumps(value, indent=2, sort_keys=True) + "\n").encode())

    def command(self, label, argv, cwd, timeout, stdout):
        entry = {"label": label, "command": argv, "cwd": str(cwd), "timeout_seconds": timeout, "exit_code": 0,
                 "timed_out": False, "launch_error": None}
        for key, raw in (("stdout", stdout), ("stderr", b"")):
            path = self.root / (label + "." + key); path.write_bytes(raw)
            entry[key] = {"path": path.name, **b.binding(path)}
        self.commands.append(entry)

    def refresh_result(self):
        self.save("result.json", {"status": "materialized", "identity": self.identity,
                  "plan": b.binding(self.root / "plan.json"), "materialization": b.binding(self.root / "materialization.json")})

    def test_exact_synthetic_transport_fixture(self):
        result = b.authenticate_materialization(self.root, self.plan, self.identity)
        self.assertEqual(result["derived_commit"], PLAN["source_commit"])

    def test_changed_archive_digest_even_with_updated_report_hash(self):
        self.report["archive"]["sha256"] = "0" * 64
        self.save("materialization.json", self.report); self.refresh_result()
        with self.assertRaises(ValueError): b.authenticate_materialization(self.root, self.plan, self.identity)

    def test_wrong_object_store_command(self):
        self.commands[1]["command"][self.commands[1]["command"].index("--repository") + 1] = "/other/store"
        self.save("commands.json", self.commands)
        with self.assertRaises(ValueError): b.authenticate_materialization(self.root, self.plan, self.identity)

    def test_changed_materializer_timeout(self):
        self.commands[1]["timeout_seconds"] = 301; self.save("commands.json", self.commands)
        with self.assertRaises(ValueError): b.authenticate_materialization(self.root, self.plan, self.identity)

    def test_false_write_or_repository_change(self):
        original = copy.deepcopy(self.report)
        for field in ("wrote_only_content_addressed_git_objects", "repository_state_after"):
            changed = copy.deepcopy(original)
            if field == "repository_state_after": changed[field]["head"] = "0" * 40
            else: changed[field] = False
            self.save("materialization.json", changed); self.refresh_result()
            with self.subTest(field=field), self.assertRaises(ValueError): b.authenticate_materialization(self.root, self.plan, self.identity)

    def test_changed_assignment_with_same_complete_leaf_coverage(self):
        a, c = self.plan["shards"][:2]
        a["cell_ids"][0], c["cell_ids"][0] = c["cell_ids"][0], a["cell_ids"][0]
        for shard in (a, c):
            nums = sorted(int(x.split(":")[1]) for x in shard["cell_ids"])
            shard["cell_ids"] = [f"baseline:{x}" for x in nums]
            shard["exports"] = self.plan["common_modules"] + [f"E128Session82f0.FullExplicit.Baseline.Cell{x:04d}" for x in nums]
        b.validate_plan(self.plan)
        self.save("plan.json", self.plan); self.refresh_result()
        with self.assertRaises(ValueError): b.authenticate_materialization(self.root, self.plan, self.identity)


if __name__ == "__main__":
    unittest.main(verbosity=2)
