"""Focused synthetic adapter checks. No Lean, network, Git operations, or native verdict."""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import sys
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

sys.dont_write_bytecode = True
PACKET = Path(__file__).resolve().parent
WORKSPACE = PACKET.parents[2]
DRIVER = PACKET / "research/math-fleet/workers/w03/replay-verification/verify_erdos1052_replay_helper.py"
WORKFLOW = PACKET / ".github/workflows/math-fleet-w03-erdos1052-replay-helper.yml"
FROZEN = WORKSPACE / "lean-execution-plan/evidence/verify.py"


def module(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    value = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(value)
    return value


class AdapterTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory(prefix="adapter-fixture-", dir=PACKET)
        self.root = Path(self.temp.name)
        self.env = patch.dict(os.environ, {
            "GITHUB_WORKSPACE": str(self.root), "GITHUB_REPOSITORY": "tharunekam/open-math-agents",
            "GITHUB_REF": "refs/heads/research/math-fleet/w03", "GITHUB_EVENT_NAME": "push",
            "GITHUB_SHA": "b" * 40, "GITHUB_EVENT_PATH": str(self.root / "event.json"),
            "ELAN_HOME": str(self.root / ".elan"), "OMA_FC": str(self.root / "fc"),
            "LEAN_NUM_THREADS": "1", "GITHUB_STEP_SUMMARY": "", "GITHUB_OUTPUT": "",
        })
        self.env.start()
        self.a = module("helper_adapter_test", DRIVER)
        self.v = module("frozen_verifier_test", FROZEN)
        self.v.PINS["checker_repository"] = self.a.OWNER
        self.proof = (PACKET.parent / "candidate" / (self.a.TARGET + ".lean")).read_bytes()
        self.parents = ["b" * 40, "c" * 40]
        self.changed = [self.a.WORKFLOW_PATH, self.a.DRIVER_PATH]
        self.parent_blob = self.a.PARENT_BLOB
        self.heads = {self.v.SOURCE: self.a.SOURCE_COMMIT, self.root / "request": "b" * 40}
        self.v.head = lambda repo, want: self.a.require(self.heads.get(repo) == want, "fixture checkout mismatch")
        self.v.git = self.git
        for path, data in ((self.root / "request" / self.a.DRIVER_PATH, DRIVER.read_bytes()),
                           (self.root / "request" / self.a.WORKFLOW_PATH, WORKFLOW.read_bytes()),
                           (self.v.CHECKER / self.a.PROOF_PATH, self.proof)):
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(data)
        self.event = {"before": "c" * 40, "after": "b" * 40, "forced": False, "deleted": False}
        self.write_event()
        self.a.validate(self.v)
        self.lint = json.loads((PACKET.parent / "original/verdict.json").read_text())
        for key in ("verdict", "reason", "log"):
            self.lint.pop(key)
        self.v.write_json("lint.json", self.lint)
        self.v.write_json("verdict.json", {**self.lint, "verdict": "accepted"})
        self.v.write_json("checker-exit.json", {"exit_code": 0, "argv": ["bash", "tools/check.sh", self.a.PROOF_PATH, str(self.v.OUT / "verdict.json")]})
        self.v.write_json("environment.json", {"fixture_only": True})
        self.v.write_json("provenance.json", {"fixture_only": True})
        self.v.write_json("helper-environment.json", {"status": "validated", "fc_manifest_sha256": self.a.FC_MANIFEST_SHA256,
                          "environment_sha256": self.v.digest((self.v.OUT / "environment.json").read_bytes())})
        self.v.write_json("helper-check-environment.json", {"credential_environment_forwarded": False})
        self.v.CHECKER_HASHES = {"tools/check.sh": self.v.digest(b"synthetic checker fixture\n")}
        (self.v.CHECKER / "tools").mkdir()
        (self.v.CHECKER / "tools/check.sh").write_bytes(b"synthetic checker fixture\n")
        for name, data in (("source.lean", self.proof), ("compiled-submission.lean", self.proof + self.a.SUFFIX),
                           ("build.log", b"synthetic import success\n"),
                           ("proof.log", b"'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]\n")):
            (self.v.OUT / name).write_bytes(data)
        real_lake = str(self.root / ".elan/bin/lake")
        for name, argv in (("build-invocation.json", [real_lake, "build", self.a.IMPORT]),
                           ("proof-invocation.json", [real_lake, "env", "lean", "OMASubmission_123.lean"])):
            self.v.write_json(name, {"exit_code": 0, "cwd": str(self.v.FC), "argv": argv,
                             "lean_num_threads": "1", "compiled_sha256": self.a.COMPILED_SHA256})

    def tearDown(self):
        self.env.stop()
        self.temp.cleanup()

    def git(self, repo, *args, **kwargs):
        if args[:1] == ("rev-list",):
            out = " ".join(self.parents).encode()
        elif args[:1] == ("diff",):
            out = "\n".join(self.changed).encode()
        elif args == ("show", "HEAD:" + self.a.PROOF_PATH):
            out = self.proof
        elif args == ("rev-parse", "HEAD:" + self.a.PARENT_PATH):
            out = self.parent_blob.encode()
        else:
            raise AssertionError((repo, args))
        return SimpleNamespace(stdout=out)

    def write_event(self):
        (self.root / "event.json").write_text(json.dumps(self.event))

    def amend(self, name, **changes):
        d = self.v.read_json(self.v.OUT / name)
        d.update(changes)
        self.v.write_json(name, d)

    def finish(self):
        self.a.finalize(self.v)
        return self.v.read_json(self.v.OUT / "helper-result.json")["status"]

    def test_fixed_source_guard_and_verifier(self):
        self.assertEqual(self.v.digest(FROZEN.read_bytes()), self.a.VERIFIER_SHA256)
        self.assertEqual(self.v.digest(self.proof), self.a.PROOF_SHA256)
        self.assertEqual(self.v.blob_id(self.proof), self.a.PROOF_BLOB)
        self.assertEqual(len(self.proof + self.a.SUFFIX), 8302)
        self.assertEqual(self.v.digest(self.proof + self.a.SUFFIX), self.a.COMPILED_SHA256)
        self.assertEqual(self.v.expected_submission(self.lint, self.proof), (self.proof + self.a.SUFFIX, self.a.GUARD))

    def test_valid_request_and_complete_synthetic_evidence(self):
        self.assertEqual(self.v.request()["source_commit"], self.a.SOURCE_COMMIT)
        self.assertEqual(self.finish(), "kernel_checked")

    def test_wrong_scope(self):
        for key, value in (("GITHUB_REPOSITORY", "wrong/repository"), ("GITHUB_REF", "refs/heads/research/math-fleet/w07"),
                           ("GITHUB_EVENT_NAME", "workflow_dispatch")):
            with self.subTest(key=key), patch.dict(os.environ, {key: value}), self.assertRaises(ValueError):
                self.a.validate(self.v)

    def test_unpinned_source(self):
        with patch.object(self.a, "SOURCE_COMMIT", "SOURCE_COMMIT_PENDING_PUBLICATION"), self.assertRaises(ValueError):
            self.a.validate(self.v)

    def test_non_single_commit_requests(self):
        for field, value in (("forced", True), ("deleted", True), ("before", "d" * 40), ("after", "d" * 40)):
            with self.subTest(field=field):
                old = self.event[field]
                self.event[field] = value
                self.write_event()
                with self.assertRaises(ValueError):
                    self.a.validate(self.v)
                self.event[field] = old
        self.write_event()
        self.parents.append("d" * 40)
        with self.assertRaises(ValueError):
            self.a.validate(self.v)

    def test_unrelated_or_empty_request_changes(self):
        for paths in ([], [self.a.PROOF_PATH], [self.a.DRIVER_PATH, "research/math-fleet/CONTROL.json"]):
            self.changed = paths
            with self.subTest(paths=paths), self.assertRaises(ValueError):
                self.a.validate(self.v)

    def test_source_snapshot_and_request_binding(self):
        for field, value in (("source_commit", "d" * 40), ("proof_sha256", "0" * 64), ("proof_git_blob", "0" * 40)):
            original = (self.v.OUT / "request.json").read_bytes()
            self.amend("request.json", **{field: value})
            with self.subTest(field=field), self.assertRaises(ValueError):
                self.a.source_contract(self.v)
            (self.v.OUT / "request.json").write_bytes(original)
        self.proof += b"\n"
        with self.assertRaises(ValueError):
            self.a.source_contract(self.v)

    def test_registered_parent_is_checked_before_prepare(self):
        self.parent_blob = "0" * 40
        self.v.prepare = lambda: self.fail("must stop before official preparation")
        with self.assertRaisesRegex(ValueError, "parent reduction"):
            self.a.prepare(self.v)

    def test_environment_is_allowlisted(self):
        os.environ.update(GH_TOKEN="fixture", ACTIONS_RUNTIME_TOKEN="fixture", LEAN_PATH="fixture", GITHUB_TOKEN="fixture")
        observed = {}
        self.v.check = lambda: observed.update(os.environ)
        self.a.check(self.v)
        for key in ("GH_TOKEN", "ACTIONS_RUNTIME_TOKEN", "LEAN_PATH", "GITHUB_TOKEN", "GITHUB_SHA"):
            self.assertNotIn(key, observed)
        self.assertEqual(observed["LEAN_NUM_THREADS"], "1")
        self.assertEqual(observed["GIT_CONFIG_GLOBAL"], "/dev/null")

    def test_nonzero_boolean_and_timeout_exits_reject(self):
        for name in ("checker-exit.json", "build-invocation.json", "proof-invocation.json"):
            for value in (False, True, 1, 124):
                with self.subTest(name=name, value=value):
                    self.amend(name, exit_code=value)
                    self.assertNotEqual(self.finish(), "kernel_checked")
                    self.amend(name, exit_code=0)

    def test_compiler_invocation_tamper(self):
        for name, field, value in (("build-invocation.json", "argv", ["lake", "build", self.a.IMPORT]),
                                    ("proof-invocation.json", "cwd", str(self.root)),
                                    ("proof-invocation.json", "argv", [str(self.root / ".elan/bin/lake"), "env", "lean", "Other.lean"]),
                                    ("proof-invocation.json", "compiled_sha256", "0" * 64),
                                    ("proof-invocation.json", "lean_num_threads", "2")):
            original = (self.v.OUT / name).read_bytes()
            self.amend(name, **{field: value})
            with self.subTest(name=name, field=field):
                self.assertNotEqual(self.finish(), "kernel_checked")
            (self.v.OUT / name).write_bytes(original)

    def test_missing_duplicate_or_forbidden_axioms(self):
        good = (self.v.OUT / "proof.log").read_bytes()
        for data in (b"no axiom report\n", good + good, b"'OMA.solution' depends on axioms: [sorryAx]\n"):
            (self.v.OUT / "proof.log").write_bytes(data)
            self.assertNotEqual(self.finish(), "kernel_checked")

    def test_bytes_environment_runtime_and_request_tamper(self):
        for path in (self.v.OUT / "compiled-submission.lean", self.v.OUT / "source.lean",
                     self.v.OUT / "environment.json", self.root / "request" / self.a.DRIVER_PATH):
            original = path.read_bytes()
            path.write_bytes(original + b"\n")
            with self.subTest(path=path.name):
                self.assertNotEqual(self.finish(), "kernel_checked")
            path.write_bytes(original)
        self.amend("helper-check-environment.json", credential_environment_forwarded=True)
        self.assertNotEqual(self.finish(), "kernel_checked")
        self.amend("helper-check-environment.json", credential_environment_forwarded=False)
        self.amend("validation.json", request_sha256="0" * 64)
        self.assertNotEqual(self.finish(), "kernel_checked")


if __name__ == "__main__":
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(AdapterTests)
    result = unittest.TextTestRunner(verbosity=2).run(suite)
    record = {"status": "PASS" if result.wasSuccessful() else "FAIL", "test_methods": result.testsRun,
              "scope": "synthetic adapter gates; no Lean, Git, network, or native verdict",
              "driver_sha256": hashlib.sha256(DRIVER.read_bytes()).hexdigest(),
              "workflow_sha256": hashlib.sha256(WORKFLOW.read_bytes()).hexdigest(),
              "test_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
    (PACKET / "OFFLINE_TEST_RESULT.json").write_text(json.dumps(record, indent=2, sort_keys=True) + "\n")
    sys.exit(0 if result.wasSuccessful() else 1)
