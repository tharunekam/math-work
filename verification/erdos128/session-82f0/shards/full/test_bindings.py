#!/usr/bin/env python3
"""Transport rejection tests only: fixture bytes are not Lean proof objects.

No fixture has a proof verdict, compiler/kernel receipt or mathematical claim.
The authenticated tiny run supplied the real positive integration test; this
file retains its transport/environment regression checks for the full adapter.
"""
import json
import os
from pathlib import Path
import shutil
import sys
import tempfile
import unittest

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
from bundles import (authenticate_environment, binding, byte_binding, check_command,
                     file_at, merge_object_binding, module_name, raw_commands,
                     read_json, safe_path, validate_object_inventory)


class RejectionTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory(prefix="binding-test-", dir=Path(__file__).resolve().parent)
        self.root = Path(self.temp.name)

    def tearDown(self):
        self.temp.cleanup()

    def fixture(self):
        name = "E128Session82f0.TransportTestOnly"
        obj = self.root / "objects/E128Session82f0/TransportTestOnly.olean"
        obj.parent.mkdir(parents=True)
        obj.write_bytes(b"TEST ONLY: these are not Lean object bytes\n")
        (self.root / "manifest.json").write_bytes(b"{}\n")
        return obj, {"module": name, **binding(obj)}

    def test_canonical_paths(self):
        self.assertEqual(str(safe_path("objects/E128Session82f0/A.olean")), "objects/E128Session82f0/A.olean")
        for path in ("/abs", "../escape", "a/../b", "a//b", "./a", "a\\b", "a:b"):
            with self.subTest(path=path), self.assertRaises(ValueError):
                safe_path(path)

    def test_symlink_rejected(self):
        (self.root / "data").write_bytes(b"fixture")
        (self.root / "link").symlink_to(self.root / "data")
        with self.assertRaises(ValueError):
            file_at(self.root, "link")

    def test_reserved_and_shadowing_modules_rejected(self):
        for name in ("E128Expected82f0", "E128AxiomAudit82f0", "Mathlib", "Init", "A/Bad"):
            with self.subTest(name=name), self.assertRaises(ValueError):
                module_name(name, exported=True)

    def test_inventory_binding_pass_and_altered_bytes_rejected(self):
        obj, entry = self.fixture()
        validate_object_inventory(self.root, [entry])
        obj.write_bytes(obj.read_bytes() + b"altered")
        with self.assertRaises(ValueError):
            validate_object_inventory(self.root, [entry])

    def test_missing_object_rejected(self):
        obj, entry = self.fixture()
        obj.unlink()
        with self.assertRaises(ValueError):
            validate_object_inventory(self.root, [entry])

    def test_extra_object_rejected(self):
        _, entry = self.fixture()
        (self.root / "objects/E128Session82f0/Unexpected.olean").write_bytes(b"fixture")
        with self.assertRaises(ValueError):
            validate_object_inventory(self.root, [entry])

    def test_reserved_guard_object_rejected(self):
        _, entry = self.fixture()
        (self.root / "objects/E128Expected82f0.olean").write_bytes(b"fixture")
        with self.assertRaises(ValueError):
            validate_object_inventory(self.root, [entry])

    def test_duplicate_manifest_entry_rejected(self):
        _, entry = self.fixture()
        with self.assertRaises(ValueError):
            validate_object_inventory(self.root, [entry, entry])

    def test_shared_dependency_mismatch_rejected(self):
        name = "E128Session82f0.SharedTestOnly"
        canonical = {}
        first = byte_binding(b"first transport fixture")
        merge_object_binding(canonical, name, first, self.root / "first")
        merge_object_binding(canonical, name, first, self.root / "same")
        with self.assertRaises(ValueError):
            merge_object_binding(canonical, name, byte_binding(b"other fixture"), self.root / "other")
        self.assertEqual(canonical[name][0], first)

    def test_changed_command_cwd_timeout_arguments_rejected(self):
        command = {"command": ["lean", "-DwarningAsError=true"], "cwd": "/recorded/build", "timeout_seconds": 1800}
        check_command(command, command["command"], command["cwd"], 1800)
        for key, value in (("cwd", "/other/build"), ("timeout_seconds", 3600), ("command", ["lean"])):
            changed = dict(command)
            changed[key] = value
            with self.subTest(key=key), self.assertRaises(ValueError):
                check_command(changed, command["command"], command["cwd"], 1800)


@unittest.skipUnless(os.environ.get("E128_ACCEPTED_ENVIRONMENT_FIXTURE"),
                     "Optional actual accepted raw environment fixture was not supplied")
class ActualEnvironmentRejectionTests(unittest.TestCase):
    """Mutate copies of an authenticated accepted environment, never source files."""
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory(prefix="environment-test-", dir=Path(__file__).resolve().parent)
        self.root = Path(self.temp.name) / "environment"
        shutil.copytree(os.environ["E128_ACCEPTED_ENVIRONMENT_FIXTURE"], self.root)
        self.runtime = read_json(self.root / "runtime.json")

    def tearDown(self):
        self.temp.cleanup()

    def save(self, name, value):
        (self.root / name).write_bytes((json.dumps(value, indent=2, sort_keys=True) + "\n").encode())

    def mutate_output(self, label, data):
        commands = read_json(self.root / "commands.json")
        command = next(c for c in commands if c["label"] == label)
        stream = self.root / command["stdout"]["path"]
        stream.write_bytes(data)
        command["stdout"].update(binding(stream))
        self.save("commands.json", commands)

    def test_actual_accepted_environment(self):
        authenticate_environment(self.root, self.runtime)

    def test_unprepared_result_rejected(self):
        value = read_json(self.root / "result.json")
        value["status"] = "environment_fault"
        self.save("result.json", value)
        with self.assertRaises(ValueError):
            authenticate_environment(self.root, self.runtime)

    def test_changed_manifest_revision_even_with_updated_hash_rejected(self):
        manifest = read_json(self.root / "lake-manifest.json")
        manifest["packages"][0]["rev"] = "0" * 40
        self.save("lake-manifest.json", manifest)
        result = read_json(self.root / "result.json")
        result["formal_manifest"] = binding(self.root / "lake-manifest.json")
        self.save("result.json", result)
        with self.assertRaises(ValueError):
            authenticate_environment(self.root, self.runtime)

    def test_changed_raw_formal_commit_even_with_updated_stream_hash_rejected(self):
        self.mutate_output("formal-commit", b"0000000000000000000000000000000000000000\n")
        with self.assertRaises(ValueError):
            authenticate_environment(self.root, self.runtime)

    def test_changed_raw_package_commit_even_with_updated_stream_hash_rejected(self):
        self.mutate_output("package-mathlib", b"0000000000000000000000000000000000000000\n")
        with self.assertRaises(ValueError):
            authenticate_environment(self.root, self.runtime)

    def test_changed_raw_compiler_identity_rejected(self):
        self.mutate_output("compiler-version", b"different compiler\n")
        with self.assertRaises(ValueError):
            authenticate_environment(self.root, self.runtime)

    def test_duplicate_raw_command_label_rejected(self):
        commands = read_json(self.root / "commands.json")
        commands.append(commands[-1])
        self.save("commands.json", commands)
        with self.assertRaises(ValueError):
            authenticate_environment(self.root, self.runtime)

    def test_changed_environment_cwd_and_timeout_rejected(self):
        original = read_json(self.root / "commands.json")
        for field, value in (("cwd", "/wrong/formal"), ("timeout_seconds", 3600)):
            commands = json.loads(json.dumps(original))
            next(c for c in commands if c["label"] == "formal-commit")[field] = value
            self.save("commands.json", commands)
            with self.subTest(field=field), self.assertRaises(ValueError):
                authenticate_environment(self.root, self.runtime)


if __name__ == "__main__":
    unittest.main(verbosity=2)
