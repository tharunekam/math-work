"""Offline negative gates. Synthetic logs test the adapter, never certify Lean."""
import copy
import importlib.util
import json
import os
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
SPEC = importlib.util.spec_from_file_location("helper_runner", HERE / "helper_runner.py")
r = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(r)
REQUEST_RAW = (HERE / "tests/weighted-accepted-request.json").read_bytes()
REQUEST = r.validate_request(REQUEST_RAW)
MISSING_REQUEST = r.validate_request((HERE / "tests/missing-prime-accepted-request.json").read_bytes())
PARTITION_TEMPLATE = json.loads((HERE / "tests/partition-request.template.json").read_bytes())
PARTITION_REQUEST = r.validate_request((HERE / "tests/partition-accepted-request.json").read_bytes())
FOURTH_TEMPLATE = json.loads((HERE / "tests/finite-product-request.template.json").read_bytes())
FOURTH_REQUEST = r.validate_request((HERE / "tests/finite-product-accepted-request.json").read_bytes())
FIFTH_TEMPLATE = json.loads((HERE / "request.template.json").read_bytes())
# Synthetic snapshot metadata for offline schema/binding tests only. This is
# never written as the workflow's request.json or used for a remote operation.
FIFTH_REQUEST = r.validate_request(json.dumps({**FIFTH_TEMPLATE,
    "source_commit": "1" * 40, "request_id": "synthetic-general-integrality-profile-test"}).encode())
SOURCE_DIR = Path(os.environ.get("FLEET_HELPER_TEST_SOURCE_DIR", str(HERE.parents[4] / r.SOURCE_DIRECTORY)))
HELPER = (SOURCE_DIR / "WeightedDivisorParity.lean").read_bytes()
GUARD = (SOURCE_DIR / "WeightedDivisorParityGuard.lean").read_bytes()
MISSING_HELPER = (SOURCE_DIR / "MissingOddPrime.lean").read_bytes()
MISSING_GUARD = (SOURCE_DIR / "MissingOddPrimeGuard.lean").read_bytes()
PARTITION_HELPER = (SOURCE_DIR / "partition-contribution/PartitionContributionParity.lean").read_bytes()
PARTITION_GUARD = (SOURCE_DIR / "partition-contribution/PartitionContributionParityGuard.lean").read_bytes()
FOURTH_SOURCE_DIR = Path(os.environ.get("FLEET_FOURTH_HELPER_TEST_SOURCE_DIR", str(SOURCE_DIR / "finite-product")))
FOURTH_HELPER = (FOURTH_SOURCE_DIR / "FiniteProductParity.lean").read_bytes()
FOURTH_GUARD = (FOURTH_SOURCE_DIR / "FiniteProductParityGuard.lean").read_bytes()
FIFTH_SOURCE_DIR = Path(os.environ.get("FLEET_FIFTH_HELPER_TEST_SOURCE_DIR", str(SOURCE_DIR / "general-integrality")))
FIFTH_HELPER = (FIFTH_SOURCE_DIR / "GeneralIntegrality.lean").read_bytes()
FIFTH_GUARD = (FIFTH_SOURCE_DIR / "GeneralIntegralityGuard.lean").read_bytes()


class HelperRunnerTests(unittest.TestCase):
    def test_real_request_and_source_bytes(self):
        self.assertEqual(REQUEST["source_repository"], r.REPOSITORY)
        r.check_bytes(HELPER, REQUEST["helper_sha256"], REQUEST["helper_git_blob"])
        r.check_bytes(GUARD, REQUEST["guard_sha256"], REQUEST["guard_git_blob"])
        compiled, named = r.compiled_bytes(HELPER, GUARD)
        self.assertIn(GUARD, compiled)
        self.assertEqual(compiled.count(b"#print axioms "), 4)
        for name in r.GUARD_THEOREMS:
            self.assertIn(("theorem " + name).encode(), named)

    def test_request_rejects_wrong_repo_path_pin_and_mutable_ref(self):
        bad = {"source_repository": "unrelated/private", "source_commit": "main",
               "helper_path": "research/math-fleet/workers/w10/helper.lean", "guard_path": "../guard.lean",
               "guard_sha256": "0" * 64, "guard_git_blob": "0" * 40,
               "lean_toolchain": "leanprover/lean4:nightly", "worker": "w10", "purpose": "catalog_acceptance",
               "schema_version": True, "theorem_names": [r.THEOREMS[0]]}
        for key, value in bad.items():
            with self.subTest(field=key), self.assertRaises(ValueError):
                r.validate_request(json.dumps({**REQUEST, key: value}).encode())

    def test_unknown_and_duplicate_request_fields(self):
        with self.assertRaises(ValueError):
            r.validate_request(json.dumps({**REQUEST, "command": "arbitrary"}).encode())
        with self.assertRaises(ValueError):
            r.validate_request(REQUEST_RAW.rstrip()[:-1] + b', "worker": "w03"}')

    def test_hash_mismatch_symlink_and_executable_rejected(self):
        for data, mode, blob in ((HELPER + b"\n", "100644", None), (HELPER, "120000", None),
                                 (HELPER, "100755", None), (HELPER, "100644", "0" * 40)):
            with self.subTest(mode=mode, blob=blob), self.assertRaises(ValueError):
                r.check_bytes(data, REQUEST["helper_sha256"], REQUEST["helper_git_blob"], mode, blob)

    def test_shortcuts_and_swallowed_guard_rejected(self):
        for suffix in (b"\nsorry\n", b"\n#eval 1\n", b"\nrun_tac skip\n", b"\nnative_decide\n",
                       b"\nset_option debug.skipKernelTC true\n", b"\n/- not closed", b'\ntrace "fake"\n'):
            with self.subTest(suffix=suffix), self.assertRaises(ValueError):
                r.compiled_bytes(HELPER + suffix, GUARD)
        with self.assertRaises(ValueError):
            r.compiled_bytes(HELPER, GUARD + b"\n")

    def test_push_and_changed_path_boundary(self):
        env = {"GITHUB_REPOSITORY": r.REPOSITORY, "GITHUB_EVENT_NAME": "push", "GITHUB_REF": r.BRANCH}
        event = {"before": "a" * 40, "after": "b" * 40, "forced": False, "deleted": False}
        with patch.dict(os.environ, env, clear=True):
            r.validate_push(event, "a" * 40, "b" * 40, {r.REQUEST_PATH})
            for altered in ({**event, "before": "c" * 40}, {**event, "forced": True}, {**event, "deleted": True}):
                with self.assertRaises(ValueError):
                    r.validate_push(altered, "a" * 40, "b" * 40, {r.REQUEST_PATH})
            with self.assertRaises(ValueError):
                r.validate_push(event, "a" * 40, "b" * 40, {"research/math-fleet/workers/w10/STATE.json"})
            with patch.dict(os.environ, {"GITHUB_REF": "refs/heads/research/math-fleet/w10"}), self.assertRaises(ValueError):
                r.validate_push(event, "a" * 40, "b" * 40, {r.REQUEST_PATH})

    def test_compiler_environment_drops_tokens_and_injected_lean_options(self):
        with patch.dict(os.environ, {"GITHUB_TOKEN": "not-a-real-token", "ACTIONS_RUNTIME_TOKEN": "not-real",
                                     "PRIVATE_DATA": "synthetic", "LEAN_PATH": "unreviewed", "LEAN_NUM_THREADS": "16"}, clear=True):
            self.assertEqual(r.compiler_environment(), {"LEAN_NUM_THREADS": "1"})

    def test_deduplication_key_tracks_math_bytes_not_new_labels(self):
        self.assertEqual(r.verification_key(REQUEST), r.verification_key({**REQUEST, "request_id": "another-label", "source_commit": "d" * 40}))
        self.assertNotEqual(r.verification_key(REQUEST), r.verification_key({**REQUEST, "helper_sha256": "d" * 64}))

    def test_accepted_weighted_verification_identity_is_unchanged(self):
        # Compare with retained actual run 46352524179; do not run Lean again.
        compiled, named = r.compiled_bytes(HELPER, GUARD)
        self.assertEqual(r.verification_key(REQUEST), "8b2e8ff2af7b41d41554d0f7c366530bb446d5a3fd46c46c8f6cca49e6e333a3")
        self.assertEqual(r.digest(compiled), "450a61ca54a78201387f06badd736277c37c2faaf0ca4833fcfae743f1a2eb72")
        self.assertEqual(r.digest(named), "10d02fbc4e5e63ea4b77ece397f9bee14ad3d278e7361d331cc720bdd13de54f")

    def test_accepted_missing_prime_verification_identity_is_unchanged(self):
        compiled, named = r.compiled_bytes(MISSING_HELPER, MISSING_GUARD)
        self.assertEqual(r.verification_key(MISSING_REQUEST), "f7c659e8541210e5597771d0d61f0ee9ca93b1a0dd80550d4bd2b90b3ce707fa")
        self.assertEqual(r.digest(compiled), "a135de8c68970134ab72ed484299c6dc30a75c8ecf0f1c961a52dba862905104")
        self.assertEqual(r.digest(named), "1b91ec3cd0ef320d3398fc467049bab2ef5819af427fdc9ec269bb9af2180aae")

    def test_accepted_partition_verification_identity_is_unchanged(self):
        # Compare with retained actual run 46356228050; do not run Lean again.
        compiled, named = r.compiled_bytes(PARTITION_HELPER, PARTITION_GUARD)
        self.assertEqual(r.verification_key(PARTITION_REQUEST), "b706763893197744bd47802eebbd5bd1d46d4041d56750fffab7717774679250")
        self.assertEqual(r.digest(compiled), "b8a9d80912e7eaf47b869c07b21104cd33a4f5485c1c85d0e4fc5ebf5b57d32e")
        self.assertEqual(r.digest(named), "e804b7c45cf10d86e8b011424d99c790ece790065271abc361850592e0b7f884")

    def test_accepted_fourth_verification_identity_is_unchanged(self):
        # Compare with retained actual run 46359815106; do not run Lean again.
        compiled, named = r.compiled_bytes(FOURTH_HELPER, FOURTH_GUARD)
        self.assertEqual(r.verification_key(FOURTH_REQUEST), "2a20e0fd412080c3d213d43c706eb052148b9a5db36564a7c3a96ee05a2e6beb")
        self.assertEqual(r.digest(compiled), "70f2d27ceb3a06520033f04ffdfa2f33f6dc37ef34b2d1710f559010171313aa")
        self.assertEqual(r.digest(named), "e42f5ea4654607d1113ba47aa6d242ba03c62e00e1e44f4cfb136ef3e2882dd2")

    def test_fifth_profile_exact_input_and_unpinned_template(self):
        with self.assertRaises(ValueError):
            r.validate_request(json.dumps(FIFTH_TEMPLATE).encode())
        profile = r.request_profile(FIFTH_REQUEST)
        r.check_bytes(FIFTH_HELPER, FIFTH_REQUEST["helper_sha256"], FIFTH_REQUEST["helper_git_blob"])
        r.check_bytes(FIFTH_GUARD, FIFTH_REQUEST["guard_sha256"], FIFTH_REQUEST["guard_git_blob"])
        compiled, named = r.compiled_bytes(FIFTH_HELPER, FIFTH_GUARD)
        self.assertIn(FIFTH_GUARD, compiled)
        self.assertEqual(compiled.count(b"#print axioms "), 18)
        self.assertEqual(len(profile["theorem_names"]), 9)
        self.assertEqual(len(profile["guard_theorems"]), 9)
        for name in profile["guard_theorems"]:
            self.assertIn(("theorem " + name).encode(), named)
        for previous in (REQUEST, MISSING_REQUEST, PARTITION_REQUEST, FOURTH_REQUEST):
            self.assertNotEqual(r.verification_key(FIFTH_REQUEST), r.verification_key(previous))

    def test_missing_prime_request_and_six_report_input(self):
        profile = r.request_profile(MISSING_REQUEST)
        r.check_bytes(MISSING_HELPER, MISSING_REQUEST["helper_sha256"], MISSING_REQUEST["helper_git_blob"])
        r.check_bytes(MISSING_GUARD, MISSING_REQUEST["guard_sha256"], MISSING_REQUEST["guard_git_blob"])
        compiled, named = r.compiled_bytes(MISSING_HELPER, MISSING_GUARD)
        self.assertIn(MISSING_GUARD, compiled)
        self.assertEqual(compiled.count(b"#print axioms "), 6)
        self.assertEqual(len(profile["theorem_names"]), 3)
        for name in profile["guard_theorems"]:
            self.assertIn(("theorem " + name).encode(), named)
        self.assertNotEqual(r.verification_key(MISSING_REQUEST), r.verification_key(REQUEST))

    def test_partition_profile_exact_input_and_unpinned_template(self):
        with self.assertRaises(ValueError):
            r.validate_request(json.dumps(PARTITION_TEMPLATE).encode())
        profile = r.request_profile(PARTITION_REQUEST)
        r.check_bytes(PARTITION_HELPER, PARTITION_REQUEST["helper_sha256"], PARTITION_REQUEST["helper_git_blob"])
        r.check_bytes(PARTITION_GUARD, PARTITION_REQUEST["guard_sha256"], PARTITION_REQUEST["guard_git_blob"])
        compiled, named = r.compiled_bytes(PARTITION_HELPER, PARTITION_GUARD)
        self.assertIn(PARTITION_GUARD, compiled)
        self.assertEqual(compiled.count(b"#print axioms "), 6)
        for name in profile["guard_theorems"]:
            self.assertIn(("theorem " + name).encode(), named)
        for previous in (REQUEST, MISSING_REQUEST):
            self.assertNotEqual(r.verification_key(PARTITION_REQUEST), r.verification_key(previous))

    def test_mixed_profiles_and_unreviewed_profile_rejected(self):
        profile_fields = ("guard_path", "guard_sha256", "guard_git_blob", "theorem_names")
        requests = (REQUEST, MISSING_REQUEST, PARTITION_REQUEST, FOURTH_REQUEST, FIFTH_REQUEST)
        for left, right in ((a, b) for a in requests for b in requests if a is not b):
            for key in profile_fields:
                with self.subTest(profile=left["helper_path"], field=key), self.assertRaises(ValueError):
                    r.validate_request(json.dumps({**left, key: right[key]}).encode())
            for fields in (profile_fields[:3], profile_fields):
                with self.subTest(profile=left["helper_path"], fields=fields), self.assertRaises(ValueError):
                    r.validate_request(json.dumps({**left, **{key: right[key] for key in fields}}).encode())
        with self.assertRaises(ValueError):
            r.validate_request(json.dumps({**REQUEST, "helper_path": r.SOURCE_DIRECTORY + "/UnreviewedHelper.lean"}).encode())

    def test_fourth_profile_exact_input_and_unpinned_template(self):
        with self.assertRaises(ValueError):
            r.validate_request(json.dumps(FOURTH_TEMPLATE).encode())
        profile = r.request_profile(FOURTH_REQUEST)
        r.check_bytes(FOURTH_HELPER, FOURTH_REQUEST["helper_sha256"], FOURTH_REQUEST["helper_git_blob"])
        r.check_bytes(FOURTH_GUARD, FOURTH_REQUEST["guard_sha256"], FOURTH_REQUEST["guard_git_blob"])
        compiled, named = r.compiled_bytes(FOURTH_HELPER, FOURTH_GUARD)
        self.assertIn(FOURTH_GUARD, compiled)
        self.assertEqual(compiled.count(b"#print axioms "), 18)
        self.assertEqual(len(profile["theorem_names"]), 9)
        self.assertEqual(len(profile["guard_theorems"]), 9)
        for name in profile["guard_theorems"]:
            self.assertIn(("theorem " + name).encode(), named)
        for previous in (REQUEST, MISSING_REQUEST, PARTITION_REQUEST):
            self.assertNotEqual(r.verification_key(FOURTH_REQUEST), r.verification_key(previous))

    def test_failed_fourth_guard_cannot_reenter_v2_profile(self):
        failed = json.loads((HERE / "tests/failed-fourth-attempt-1-request.json").read_bytes())
        failed_guard = (HERE / "tests/failed-fourth-attempt-1-guard.lean").read_bytes()
        self.assertEqual(failed["helper_path"], FOURTH_REQUEST["helper_path"])
        self.assertEqual(failed["theorem_names"], FOURTH_REQUEST["theorem_names"])
        with self.assertRaises(ValueError):
            r.validate_request(json.dumps(failed).encode())
        with self.assertRaises(ValueError):
            r.compiled_bytes(FOURTH_HELPER, failed_guard)
        with self.assertRaises(ValueError):
            r.validate_request(json.dumps({**FOURTH_REQUEST,
                "guard_sha256": failed["guard_sha256"],
                "guard_git_blob": failed["guard_git_blob"]}).encode())

    def test_compile_rejects_mixed_guard_before_starting_process(self):
        fixtures = ((REQUEST, HELPER, GUARD), (MISSING_REQUEST, MISSING_HELPER, MISSING_GUARD),
                    (PARTITION_REQUEST, PARTITION_HELPER, PARTITION_GUARD),
                    (FOURTH_REQUEST, FOURTH_HELPER, FOURTH_GUARD),
                    (FIFTH_REQUEST, FIFTH_HELPER, FIFTH_GUARD))
        cases = ((a[0], a[1], b[2]) for a in fixtures for b in fixtures if a is not b)
        for request, helper, wrong_guard in cases:
            with self.subTest(profile=request["helper_path"]), tempfile.TemporaryDirectory(prefix="helper-profile-test-", dir=Path.cwd()) as directory:
                out = Path(directory)
                with patch.object(r, "OUT", out), patch.object(r.subprocess, "Popen") as process:
                    (out / "request.json").write_text(json.dumps(request))
                    r.write_json("validation.json", {"status": "validated"})
                    r.write_json("environment.json", {})
                    (out / "helper.lean").write_bytes(helper)
                    (out / "guard.lean").write_bytes(wrong_guard)
                    with self.assertRaisesRegex(ValueError, "source SHA256 or Git blob mismatch"):
                        r.check()
                    process.assert_not_called()

    def final_result(self, alter=None, *, request=REQUEST, helper=HELPER, guard=GUARD):
        """Exercise finalization with explicitly synthetic compiler evidence."""
        profile = r.request_profile(request)
        with tempfile.TemporaryDirectory(prefix="helper-runner-test-", dir=Path.cwd()) as directory:
            base = Path(directory)
            values = {"ROOT": base, "OUT": base / "helper-evidence", "FC": base / "fc",
                      "CONTROL": base / "control", "SOURCE": base / "source"}
            with patch.multiple(r, **values), patch.object(r, "check_fc_pins"), patch.object(r, "head"), \
                    patch.object(r, "source_bytes", side_effect=lambda d, kind: helper if kind == "helper" else guard):
                r.OUT.mkdir()
                r.FC.mkdir()
                (r.OUT / "request.json").write_text(json.dumps(request))
                compiled, named = r.compiled_bytes(helper, guard)
                for name, data in (("helper.lean", helper), ("guard.lean", guard), ("compiled-helper.lean", compiled), ("named-guard.lean", named)):
                    (r.OUT / name).write_bytes(data)
                (r.FC / ("MathFleetW03Helper_" + request["request_id"] + ".lean")).write_bytes(compiled)
                files = {}
                for path in r.EXECUTABLE_PATHS:
                    destination = r.CONTROL / path
                    destination.parent.mkdir(parents=True, exist_ok=True)
                    destination.write_bytes(b"synthetic controller fixture")
                    files[path] = r.digest(destination.read_bytes())
                r.write_json("validation.json", {"status": "validated", "verification_key": r.verification_key(request)})
                r.write_json("provenance.json", {"request": request, "verification_key": r.verification_key(request),
                                                "compiled_sha256": r.digest(compiled), "verifier_files_sha256": files,
                                                "guard_theorems": profile["guard_theorems"]})
                r.write_json("environment.json", {"packages": r.PACKAGE_REVISIONS, "fc_manifest_sha256": r.FC_MANIFEST_SHA256,
                                                 "versions": {"lean": "Lean (version 4.33.1, commit " + r.LEAN_COMMIT + ", Release)"}})
                r.write_json("proof-invocation.json", {"exit_code": 0, "timed_out": False, "compiled_sha256": r.digest(compiled),
                    "argv": [str(base / ".elan/bin/lake"), "env", "lean", "MathFleetW03Helper_" + request["request_id"] + ".lean"],
                    "cwd": str(r.FC), "lean_num_threads": "1", "credential_environment_forwarded": False})
                (r.OUT / "proof.log").write_text("".join("'" + name + "' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
                                                        for name in profile["theorem_names"] + profile["guard_theorems"]))
                if alter:
                    alter()
                r.finalize()
                return r.read_json(r.OUT / "result.json")

    def test_complete_synthetic_fixture_exercises_positive_binding(self):
        result = self.final_result()
        self.assertEqual(result["status"], "kernel_checked")
        self.assertFalse(result["catalog_target_completed"])
        self.assertFalse(result["integrality_conjunct_verified"])

    def test_every_source_and_original_type_guard_report_is_required(self):
        for theorem in r.THEOREMS + r.GUARD_THEOREMS:
            def remove():
                p = r.OUT / "proof.log"
                p.write_text("\n".join(line for line in p.read_text().splitlines() if not line.startswith("'" + theorem + "'")) + "\n")
            with self.subTest(theorem=theorem):
                self.assertEqual(self.final_result(remove)["status"], "fault")

    def test_missing_prime_requires_all_six_reports_and_matching_guard_provenance(self):
        kwargs = {"request": MISSING_REQUEST, "helper": MISSING_HELPER, "guard": MISSING_GUARD}
        profile = r.request_profile(MISSING_REQUEST)
        result = self.final_result(**kwargs)
        self.assertEqual(result["status"], "kernel_checked")
        self.assertEqual(result["source_theorems"], profile["theorem_names"])
        self.assertEqual(result["guard_theorems"], profile["guard_theorems"])
        for theorem in profile["theorem_names"] + profile["guard_theorems"]:
            def remove():
                p = r.OUT / "proof.log"
                p.write_text("\n".join(line for line in p.read_text().splitlines() if not line.startswith("'" + theorem + "'")) + "\n")
            with self.subTest(theorem=theorem):
                self.assertEqual(self.final_result(remove, **kwargs)["status"], "fault")
        def mixed_provenance():
            provenance = r.read_json(r.OUT / "provenance.json")
            provenance["guard_theorems"] = r.GUARD_THEOREMS
            r.write_json("provenance.json", provenance)
        self.assertEqual(self.final_result(mixed_provenance, **kwargs)["status"], "fault")

    def test_partition_profile_requires_its_own_six_reports(self):
        kwargs = {"request": PARTITION_REQUEST, "helper": PARTITION_HELPER, "guard": PARTITION_GUARD}
        profile = r.request_profile(PARTITION_REQUEST)
        result = self.final_result(**kwargs)
        self.assertEqual(result["status"], "kernel_checked")
        self.assertEqual(result["source_theorems"], profile["theorem_names"])
        self.assertEqual(result["guard_theorems"], profile["guard_theorems"])
        for theorem in profile["theorem_names"] + profile["guard_theorems"]:
            def remove():
                p = r.OUT / "proof.log"
                p.write_text("\n".join(line for line in p.read_text().splitlines() if not line.startswith("'" + theorem + "'")) + "\n")
            with self.subTest(theorem=theorem):
                self.assertEqual(self.final_result(remove, **kwargs)["status"], "fault")
        def foreign_reports():
            previous = r.request_profile(MISSING_REQUEST)
            (r.OUT / "proof.log").write_text("".join("'" + name + "' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
                for name in previous["theorem_names"] + previous["guard_theorems"]))
        self.assertEqual(self.final_result(foreign_reports, **kwargs)["status"], "fault")

    def test_fourth_profile_requires_all_eighteen_reports(self):
        kwargs = {"request": FOURTH_REQUEST, "helper": FOURTH_HELPER, "guard": FOURTH_GUARD}
        profile = r.request_profile(FOURTH_REQUEST)
        result = self.final_result(**kwargs)
        self.assertEqual(result["status"], "kernel_checked")
        self.assertIn("eighteen axiom reports", result["reason"])
        self.assertEqual(result["source_theorems"], profile["theorem_names"])
        self.assertEqual(result["guard_theorems"], profile["guard_theorems"])
        for theorem in profile["theorem_names"] + profile["guard_theorems"]:
            def remove():
                p = r.OUT / "proof.log"
                p.write_text("\n".join(line for line in p.read_text().splitlines() if not line.startswith("'" + theorem + "'")) + "\n")
            with self.subTest(theorem=theorem):
                self.assertEqual(self.final_result(remove, **kwargs)["status"], "fault")
        for previous_request in (REQUEST, MISSING_REQUEST, PARTITION_REQUEST):
            def foreign_reports():
                previous = r.request_profile(previous_request)
                (r.OUT / "proof.log").write_text("".join("'" + name + "' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
                    for name in previous["theorem_names"] + previous["guard_theorems"]))
            with self.subTest(foreign=previous_request["helper_path"]):
                self.assertEqual(self.final_result(foreign_reports, **kwargs)["status"], "fault")

    def test_duplicate_and_forbidden_axioms_fail(self):
        def duplicate():
            p = r.OUT / "proof.log"
            p.write_text(p.read_text() + p.read_text().splitlines()[0] + "\n")
        def forbidden():
            p = r.OUT / "proof.log"
            p.write_text(p.read_text().replace("[propext, Classical.choice, Quot.sound]", "[sorryAx]", 1))
        self.assertEqual(self.final_result(duplicate)["status"], "fault")
        self.assertEqual(self.final_result(forbidden)["status"], "fault")

    def test_fifth_profile_requires_its_own_eighteen_reports(self):
        kwargs = {"request": FIFTH_REQUEST, "helper": FIFTH_HELPER, "guard": FIFTH_GUARD}
        profile = r.request_profile(FIFTH_REQUEST)
        result = self.final_result(**kwargs)
        self.assertEqual(result["status"], "kernel_checked")
        self.assertIn("eighteen axiom reports", result["reason"])
        self.assertEqual(result["source_theorems"], profile["theorem_names"])
        self.assertEqual(result["guard_theorems"], profile["guard_theorems"])
        for theorem in profile["theorem_names"] + profile["guard_theorems"]:
            def remove():
                path = r.OUT / "proof.log"
                path.write_text("\n".join(line for line in path.read_text().splitlines()
                    if not line.startswith("'" + theorem + "'")) + "\n")
            with self.subTest(theorem=theorem):
                self.assertEqual(self.final_result(remove, **kwargs)["status"], "fault")
        for previous_request in (REQUEST, MISSING_REQUEST, PARTITION_REQUEST, FOURTH_REQUEST):
            def foreign_reports():
                previous = r.request_profile(previous_request)
                (r.OUT / "proof.log").write_text("".join("'" + name +
                    "' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
                    for name in previous["theorem_names"] + previous["guard_theorems"]))
            with self.subTest(foreign=previous_request["helper_path"]):
                self.assertEqual(self.final_result(foreign_reports, **kwargs)["status"], "fault")

    def test_nonzero_and_timeout_never_pass(self):
        for code, timed_out in ((1, False), (124, True), (-9, False)):
            def change():
                invocation = r.read_json(r.OUT / "proof-invocation.json")
                invocation.update(exit_code=code, timed_out=timed_out)
                r.write_json("proof-invocation.json", invocation)
            with self.subTest(code=code):
                self.assertEqual(self.final_result(change)["status"], "rejected")

    def test_compiled_bytes_and_missing_compiler_evidence_fail(self):
        def alter():
            (r.OUT / "compiled-helper.lean").write_bytes(b"unrelated source")
        self.assertEqual(self.final_result(alter)["status"], "fault")
        self.assertEqual(self.final_result(lambda: (r.OUT / "proof-invocation.json").unlink())["status"], "fault")


if __name__ == "__main__":
    unittest.main()
