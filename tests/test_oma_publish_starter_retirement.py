"""Check recovery manifest migration and the processing of cached starters."""
from contextlib import ExitStack
import json
from pathlib import Path
from types import SimpleNamespace
from unittest import TestCase, mock

from tools import oma_publish as publisher


ROOT = Path(__file__).resolve().parents[1]
RECOVERY = ROOT / publisher.RECOVERY
MANIFEST = json.loads((RECOVERY / "manifest.json").read_text())
FOLLOWUP = json.loads((RECOVERY / "followup/manifest.json").read_text())["submission"]
RETIRED = MANIFEST["retired_upstream_batch"]


class StarterRetirementTests(TestCase):
    def setUp(self):
        recovery = mock.patch.object(publisher, "load_dependency_recovery", return_value=None)
        recovery.start()
        self.addCleanup(recovery.stop)

    def mock_archive(self, stack, manifest):
        def read_manifest(repo, revision, path):
            if path == f"{publisher.RECOVERY}/manifest.json":
                return manifest
            if path == f"{publisher.RECOVERY}/followup/manifest.json":
                return {"submission": FOLLOWUP}
            self.fail(f"Unexpected archive path: {path}")

        def diff(repo, base, head):
            if head == FOLLOWUP["fork_head"]:
                return dict.fromkeys(FOLLOWUP["files"], "c" * 40)
            self.assertEqual(head, RETIRED["head_sha"])
            return {f"proofs/old-{n}.lean": "b" * 40 for n in range(RETIRED["proof_count"])}

        stack.enter_context(mock.patch.object(publisher, "repo_json", side_effect=read_manifest))
        stack.enter_context(mock.patch.object(publisher, "git_blob", side_effect=lambda _, __, path: (ROOT / path).read_bytes()))
        return stack.enter_context(mock.patch.object(publisher, "batch_diff", side_effect=diff))

    def test_retirement_precedes_submission_and_recheck_and_preserves_handoffs(self):
        branch = RETIRED["fork_branch"]
        occupied = "proofs/oeis-a172125.R1.H1.lean"
        handoff = "proofs/oeis-a354457.lean"
        earlier = set(MANIFEST["retirement"]["conflicting_upstream_prs"])
        eligible_archive = {row["path"] for row in MANIFEST["files"]} - earlier
        prerequisites = {}
        for row in MANIFEST["files"]:
            proof_receipt = json.loads((RECOVERY / row["rerun_receipt"]).read_text())
            if parent := proof_receipt.get("prerequisite"):
                prerequisites[parent] = "a" * 40
        args = SimpleNamespace(math_work=None, oma=None, dry_run=False, formal_conjectures=None, state_dir=None)
        for initial in [None, "ready", *sorted(publisher.RECHECK)]:
            with self.subTest(initial=initial), ExitStack() as stack:
                batches = {}
                if initial is not None:
                    batches[branch] = {"branch": branch, "head": RETIRED["head_sha"], "status": initial,
                                       "files": {occupied: "1" * 40, handoff: "2" * 40}}
                state = {"batches": batches, "receipts": {}, "external_prs": {}}
                diff = self.mock_archive(stack, MANIFEST)
                def patch(name, **kwargs):
                    return stack.enter_context(mock.patch.object(publisher, name, **kwargs))

                patch("fetch_context", return_value=("main", {"targets": {}},
                                                     {"head": "d" * 40, "files": prerequisites}))
                patch("sync_fork_main", return_value={})
                patch("own_open_paths", return_value=set())
                guard = patch("competing_batch_paths", return_value=earlier)
                consider = patch("consider_batch", return_value=False)
                patch("checked_worker_candidates", return_value=[
                    {"path": path, "source": b"public proof", "digest": "e" * 64} for path in [occupied, handoff]])
                patch("archived_ready", return_value=[])
                patch("earlier_paths", return_value={})
                fresh = patch("fresh_checks", return_value=[])
                publisher.publish(args, None, state, priority_paths=guard)

                diff.assert_called_once_with(None, FOLLOWUP["canonical_base"], FOLLOWUP["fork_head"])
                self.assertEqual(consider.call_count, 1)
                self.assertEqual(consider.call_args.args[3]["branch"], FOLLOWUP["fork_branch"])
                guard.assert_called_once_with(state)
                self.assertEqual({row["path"] for row in fresh.call_args.args[4]}, eligible_archive | {handoff})
                if initial is None:
                    self.assertNotIn(branch, batches)
                else:
                    self.assertEqual(batches[branch]["status"], "retired")
                    self.assertEqual(batches[branch]["head"], RETIRED["head_sha"])

    def test_different_cached_head_on_same_branch_is_preserved(self):
        entry = {"branch": RETIRED["fork_branch"], "status": "ready", "head": "a" * 40}
        batches = {entry["branch"]: entry}
        with ExitStack() as stack:
            self.mock_archive(stack, MANIFEST)
            publisher.load_starter_batches(None, None, "main", batches)
        self.assertEqual(entry["status"], "ready")

    def test_v1_preserves_both_starters(self):
        batches = {}
        with ExitStack() as stack:
            self.mock_archive(stack, {"schema_version": 1, "upstream_batch": RETIRED})
            publisher.load_starter_batches(None, None, "main", batches)
        self.assertEqual(set(batches), {RETIRED["fork_branch"], FOLLOWUP["fork_branch"]})

    def test_v2_manifest_has_no_active_legacy_key(self):
        self.assertEqual(MANIFEST["schema_version"], 2)
        self.assertNotIn("upstream_batch", MANIFEST)
        self.assertEqual(RETIRED["head_sha"], "b20ac3b8c337f53a464f53d3f47913d388bc8078")
        self.assertEqual(RETIRED["proof_count"], 21)
        self.assertEqual(set(MANIFEST["retirement"]["conflicting_upstream_prs"]), {
            "proofs/oeis-a172125.R1.H1.lean", "proofs/LatinSquare.growthRateZn.R1.H1.lean"})
        with ExitStack() as stack:
            diff = self.mock_archive(stack, dict(MANIFEST, upstream_batch=RETIRED))
            with self.assertRaises(publisher.Unavailable):
                publisher.load_starter_batches(None, None, "main", {})
            diff.assert_not_called()
