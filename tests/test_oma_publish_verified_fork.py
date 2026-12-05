"""Ensure an explicitly released fork travels as one checked commit."""
from contextlib import ExitStack
from copy import deepcopy
from unittest import TestCase, mock

from tools import oma_publish as publisher


class VerifiedForkTests(TestCase):
    def setUp(self):
        stack = ExitStack()
        self.addCleanup(stack.close)
        self.patch = lambda name, **kwargs: stack.enter_context(mock.patch.object(publisher, name, **kwargs))
        branch = "batch/verified-five"
        base, head = "b" * 40, "c" * 40
        revision = "a" * 40
        self.release = {"branch": branch, "base": base, "head": head, "file_count": 5,
                        "packet": f"https://github.com/tharunekam/math-work/blob/{revision}/packet.json",
                        "task": "cleanup:publish-five", "claim_commit": "e" * 40}
        self.owner = {"phase": "ready", "generation": 2, "run_id": "publisher",
                      "checkpoint": {"commit": revision, "path": "packet.json"}, "expires_at": None}
        self.files, self.sources, self.results = {}, {}, []
        for index in range(5):
            path = "reductions/Root.R1.lean" if index == 0 else f"proofs/Root.R1.H{index}.lean"
            blob = str(index + 1) * 40
            raw = f"checked source {index}".encode()
            target = f"OMA.target{index}"
            self.files[path] = {"blob": blob, "bytes": len(raw), "sha256": publisher.sha256(raw),
                                "lean_target": target, "official_lint_and_kernel": "accepted"}
            self.sources[blob] = raw
            self.results.append({"raw_verdict": {"file": path, "target": target, "ok": True, "verdict": "accepted"},
                                 "source_sha256": publisher.sha256(raw), "exit_code": 0, "axioms": ["propext"]})
        self.blobs = {path: row["blob"] for path, row in self.files.items()}
        parents = {"reductions/Previous.R1.lean": "6" * 40}
        self.packet = {"status": "READY_FOR_PUBLISH", "fork": publisher.FORK, "upstream": publisher.UPSTREAM,
                       "fork_branch": branch, "upstream_base": base, "fork_head": head, "files": self.files,
                       "exclusion_paths": [*self.files, "proofs/Root.lean"], "prerequisite_blobs": parents,
                       "prerequisites": list(parents), "pr_title": "[batch] Original proof",
                       "pr_body_file": self.release["packet"].replace("packet.json", "body.md"),
                       "clean_receipt": self.release["packet"].replace("packet.json", "receipt.json")}
        self.receipt = {"fork_repository": publisher.FORK, "fork_branch": branch, "fork_head": head,
                        "sole_parent_and_checker_commit": base, "files": self.results}
        self.registry = {"tasks": {self.release["task"]: self.owner}}
        self.docs = {publisher.VERIFIED_FORK: self.release, "packet.json": self.packet, "receipt.json": self.receipt,
                     publisher.OPERATIONS: self.registry}
        self.patch("repo_json", side_effect=lambda repo, ref, path: self.docs[path])
        self.release_tree = {publisher.VERIFIED_FORK: "7" * 40}
        self.patch("tree", side_effect=lambda repo, ref, paths: self.release_tree if paths == [publisher.VERIFIED_FORK]
                   else {path: parents[path] for path in paths if path in parents})
        self.patch("git_text", return_value=f"tree {'8' * 40}\nparent {base}\n\nOriginal author")
        self.patch("git", side_effect=lambda repo, *args, **kwargs:
                   self.sources[args[-1]] if args[0] == "cat-file" else b"")
        self.patch("git_blob", return_value=b"Original proof and worker attribution.")
        self.patch("local_commit", return_value=True)
        self.diff = self.patch("batch_diff", return_value=self.blobs)
        self.batches = {}
        self.upstream = {"head": base, "files": parents.copy()}

    def enroll(self):
        publisher.load_verified_fork("math-work", "fork", "main", self.batches)
        return self.batches[self.release["branch"]]

    def test_immutable_packet_enrolls_every_file_once_and_preserves_attribution(self):
        entry = self.enroll()
        entry["site_submission"] = "existing"
        self.assertIs(self.enroll(), entry)
        self.assertEqual(entry["files"], self.blobs)
        self.assertEqual(entry["body"], "Original proof and worker attribution.")
        self.assertEqual(entry["site_submission"], "existing")
        self.assertTrue(entry["published"])
        invalid = deepcopy(entry)
        invalid["status"] = "partially_landed"
        self.assertEqual(list(publisher.recheck_candidates("fork", [invalid])), [])

    def test_incomplete_diff_or_unaccepted_receipt_suspends_the_whole_release(self):
        entry = self.enroll()
        self.diff.return_value = dict(list(self.blobs.items())[:4])
        with self.assertRaisesRegex(ValueError, "checked file additions"):
            self.enroll()
        self.assertFalse(entry["release_current"])
        self.diff.return_value = self.blobs
        self.results[0]["source_sha256"] = "0" * 64
        with self.assertRaisesRegex(ValueError, "stock verdict"):
            self.enroll()
        self.assertFalse(entry["release_current"])

    def test_first_read_failure_reserves_the_entire_group(self):
        self.results.pop()
        with self.assertRaisesRegex(ValueError, "different file inventory"):
            self.enroll()
        entry = self.batches[self.release["branch"]]
        self.assertTrue(entry["verified_fork"])
        self.assertEqual(entry["files"], self.blobs)
        self.assertFalse(publisher.verified_fork_current("math-work", "fork", entry, self.upstream, {}))
        self.assertEqual(list(publisher.recheck_candidates("fork", [entry])), [])

    def test_released_fork_fetch_limits_depth_only_in_the_signed_checkout(self):
        git = publisher.git
        for shallow in (False, True):
            with self.subTest(shallow=shallow), \
                    mock.patch.object(publisher, "local_commit", side_effect=[False, True]), \
                    mock.patch.object(publisher, "git", wraps=git) as calls:
                publisher.load_verified_fork("math-work", "fork", "main", {}, shallow=shallow)
            fetch, = (call.args for call in calls.call_args_list if call.args[1] == "fetch")
            self.assertEqual("--depth=2" in fetch, shallow)

    def test_withdrawn_or_reclaimed_release_is_held(self):
        entry = self.enroll()
        self.assertTrue(publisher.verified_release_authorized("math-work", entry))
        self.owner["generation"] = 3
        self.assertFalse(publisher.verified_release_authorized("math-work", entry))
        self.owner["generation"] = 2
        self.release_tree.clear()
        self.assertFalse(publisher.verified_release_authorized("math-work", entry))
        publisher.load_verified_fork("math-work", "fork", "main", self.batches)
        self.assertFalse(entry["release_current"])

    def test_ancestor_occupancy_and_all_author_priority_guard_the_group(self):
        entry = self.enroll()
        self.patch("fork_tip", return_value=entry["head"])
        self.patch("existing_pr", return_value=None)
        self.patch("check_batch_inputs", return_value=True)
        pending = self.patch("earlier_paths", return_value={})
        signed = self.patch("site_earliest", return_value=set())
        prs = self.patch("competing_batch_paths", return_value=set())
        def current():
            return publisher.verified_fork_current("math-work", "fork", entry, self.upstream, {})
        self.assertTrue(current())
        paths = set(entry["exclusions"])
        pending.assert_called_with(paths, include_owner=True)
        signed.assert_called_with(paths)
        self.upstream["files"]["proofs/Root.lean"] = "9" * 40
        self.assertFalse(current())
        del self.upstream["files"]["proofs/Root.lean"]
        prs.return_value = {"proofs/Root.lean"}
        self.assertFalse(current())
        prs.return_value.clear()
        signed.return_value = {"proofs/Root.R1.H3.lean"}
        self.assertFalse(current())

    def test_signed_sender_rechecks_after_signing_and_never_emits_a_subset(self):
        entry = self.enroll()
        self.patch("existing_pr", return_value=None)
        self.patch("check_batch_inputs", return_value=True)
        self.patch("earlier_paths", return_value={})
        self.patch("worker_batch_authorized", return_value=True)
        self.patch("site_earliest", return_value=set())
        fresh = self.patch("fetch_upstream", return_value={"head": "d" * 40, "files": {}})
        guard = self.patch("verified_fork_current", side_effect=[True, False])
        def submit(repo, batch, directory, key, limits, before_post):
            self.assertEqual(batch["files"], self.blobs)
            return {"state": "live"} if before_post() else None
        send = self.patch("submit_site_batch", side_effect=submit)
        self.assertFalse(publisher.consider_batch("math-work", "fork", self.upstream, entry, None, {}, True,
                                                  site={"directory": None, "key": None, "limits": {}}))
        fresh.assert_called_once_with("fork", True)
        self.assertEqual(guard.call_count, 2)
        send.assert_called_once()
        self.assertEqual(entry["status"], "verified_fork_hold")
