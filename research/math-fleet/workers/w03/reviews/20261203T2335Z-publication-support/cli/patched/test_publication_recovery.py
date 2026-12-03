"""Exercise the publisher with disposable Git repositories and a simulated GitHub CLI."""

import contextlib
import io
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

import publish_proposal as pub


def git(repo, *args, data=None, check=True):
    return subprocess.run(["git", "-C", str(repo), *map(str, args)], input=data,
                          check=check, capture_output=True, timeout=20)


def value(repo, *args):
    return git(repo, *args).stdout.decode().strip()


class LocalRunner(pub.Runner):
    def __init__(self, directory, seed, fork):
        super().__init__(directory)
        self.seed = seed
        self.fork = fork
        self.calls = []
        self.existing = False
        self.lost_push = False
        self.lost_create = False
        self.hide_created = False
        self.moved_after_push = False
        self.wrong_body = False
        self.null_body = False
        self.closed = False
        self.multiple = False

    def ref(self):
        response = git(self.fork, "show-ref", "--verify", "--hash", pub.REF, check=False)
        return response.stdout.decode().strip() or None

    def pr(self):
        return {"number": 17, "state": "closed" if self.closed else "open", "draft": False,
                "title": pub.TITLE, "body": "different" if self.wrong_body else pub.PR_BODY.read_text(),
                "user": {"login": pub.OWNER}, "changed_files": 1,
                "head": {"ref": pub.BRANCH, "sha": self.ref(), "repo": {"full_name": pub.FORK}},
                "base": {"ref": "main", "repo": {"full_name": pub.UPSTREAM}},
                "html_url": "https://github.com/" + pub.UPSTREAM + "/pull/17"}

    def api_data(self, label, endpoint):
        if endpoint.endswith("/git/ref/heads/" + pub.BRANCH):
            head = self.ref()
            if self.moved_after_push and label == "after-push-exact-ref":
                head = value(self.seed, "rev-parse", "main")
            if head is None:
                return 404, {"message": "Not Found"}
            return 200, {"ref": pub.REF, "object": {"type": "commit", "sha": head}}
        if endpoint.endswith("/pulls"):
            count = 2 if self.multiple else 1
            return 200, [self.pr()] * count if self.existing else []
        if endpoint == "search/issues":
            return 200, {"incomplete_results": False, "total_count": 0, "items": []}
        if endpoint == "repos/" + pub.FORK:
            return 200, {"full_name": pub.FORK, "fork": True,
                         "parent": {"full_name": pub.UPSTREAM}, "permissions": {"push": True}}
        if endpoint.endswith("/actions/permissions"):
            return 200, {"enabled": False}
        if endpoint.endswith("/pulls/17"):
            item = self.pr()
            if self.null_body:
                item["body"] = None
            return 200, item
        if endpoint.endswith("/pulls/17/files"):
            return 200, [{"filename": pub.PROPOSAL_PATH, "status": "added", "sha": pub.PROPOSAL_BLOB}]
        # The unpatched publisher uses a remote comparison. The seed has these test commits.
        if "/compare/" in endpoint:
            left, right = endpoint.rsplit("/", 1)[1].split("...")
            ancestor = git(self.seed, "merge-base", "--is-ancestor", left, right, check=False)
            return 200, {"status": "ahead" if ancestor.returncode == 0 else "diverged",
                         "merge_base_commit": {"sha": value(self.seed, "merge-base", left, right)}}
        raise AssertionError("unrecognized simulated endpoint " + endpoint)

    def run(self, label, args, **kwargs):
        self.calls.append((label, list(args)))
        if label == "fresh-canonical-clone":
            args = list(args)
            args[-2] = self.seed.as_uri()
        if label == "add-fork-remote":
            args = list(args)
            args[-1] = self.fork.as_uri()
        if label == "authenticated-login":
            return 0, pub.OWNER.encode(), b""
        if label == "create-pr":
            self.existing = not self.hide_created
            return (124 if self.lost_create else 0), b"", b""
        if args[0] == "gh":
            if args[1:7] != ["api", "--hostname", "github.com", "--method", "GET", "--include"]:
                raise AssertionError("unrecognized gh command")
            status, result = self.api_data(label, args[7])
            return (0 if status == 200 else 1), (
                "HTTP/2.0 %s\r\n\r\n%s" % (status, json.dumps(result))).encode(), b""
        if label == "normal-proposal-push":
            # Include a reachable local annotated tag even when the clone correctly skipped tags.
            git(self.worktree, "tag", "-a", "local-test-tag", "-m", "local test tag")
        result = super().run(label, args, **kwargs)
        if label == "normal-proposal-push" and self.lost_push and result[0] == 0:
            return 124, b"", b""
        return result

    def count(self, label):
        return sum(name == label for name, _ in self.calls)


class PublicationRecoveryTest(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        env = {"PATH": os.environ["PATH"], "LC_ALL": "C", "GIT_ALLOW_PROTOCOL": "file",
               "GIT_CONFIG_NOSYSTEM": "1", "GIT_CONFIG_GLOBAL": os.devnull,
               "GIT_AUTHOR_NAME": "Offline Test", "GIT_AUTHOR_EMAIL": "test@example.invalid",
               "GIT_COMMITTER_NAME": "Offline Test", "GIT_COMMITTER_EMAIL": "test@example.invalid",
               "GIT_CONFIG_COUNT": "1", "GIT_CONFIG_KEY_0": "push.followTags",
               "GIT_CONFIG_VALUE_0": "true"}
        self.enterContext(patch.dict(os.environ, env, clear=True))
        self.enterContext(patch.object(pub.shutil, "which", return_value="/offline/tool"))
        self.enterContext(contextlib.redirect_stdout(io.StringIO()))
        self.seed = self.root / "upstream"
        self.fork = self.root / "fork.git"
        git(self.root, "init", "-b", "main", self.seed)
        git(self.root, "init", "--bare", self.fork)
        for repo in (self.seed, self.fork):
            git(repo, "config", "uploadpack.allowFilter", "true")
        tools_dir = self.seed / "tools"
        tools_dir.mkdir()
        # Synthetic fixture for branch/HTTP tests. The real validator is verified separately.
        (tools_dir / "proposal_check.py").write_text(
            "def known_catalogue(skip_file=None): return (set(), set())\n"
            "def check(obj, name, author=None, known=None): return []\n")
        git(self.seed, "add", "tools")
        git(self.seed, "commit", "-m", "fixture")
        self.old = value(self.seed, "rev-parse", "HEAD")
        for i in range(5):
            git(self.seed, "commit", "--allow-empty", "-m", str(i))
        self.base = value(self.seed, "rev-parse", "HEAD")
        git(self.seed, "tag", "-a", "upstream-test-tag", "-m", "upstream tag")
        self.next_dir = 0

    def runner(self):
        directory = self.root / str(self.next_dir)
        self.next_dir += 1
        directory.mkdir()
        return LocalRunner(directory, self.seed, self.fork)

    def point_fork(self, head):
        git(self.seed, "push", "--no-follow-tags", self.fork.as_uri(), head + ":" + pub.REF)

    def proposal_commit(self, mode="100644", parent=None):
        parent = parent or self.old
        git(self.seed, "read-tree", parent)
        raw = (pub.PACKAGE / "mo-474969.json").read_bytes()
        blob = git(self.seed, "hash-object", "-w", "--stdin", data=raw).stdout.decode().strip()
        self.assertEqual(blob, pub.PROPOSAL_BLOB)
        git(self.seed, "update-index", "--add", "--cacheinfo", mode + "," + blob + "," + pub.PROPOSAL_PATH)
        return value(self.seed, "commit-tree", value(self.seed, "write-tree"), "-p", parent, "-m", "proposal")

    def test_older_base_lost_responses_exact_readback_one_ref_only(self):
        self.point_fork(self.old)
        r = self.runner()
        r.lost_push = r.lost_create = True
        result = r.execute(True)
        self.assertEqual(result["head"], r.ref())
        self.assertEqual(result["pr"], 17)
        self.assertEqual(result["status"], "proposal_pr_readback_verified_after_uncertain_create")
        self.assertEqual(result["create_cli_exit"], 124)
        self.assertEqual(r.count("normal-proposal-push"), 1)
        self.assertEqual(r.count("create-pr"), 1)
        self.assertEqual(value(self.fork, "for-each-ref", "--format=%(refname)"), pub.REF)
        self.assertEqual(value(r.worktree, "tag", "-l"), "local-test-tag")

    def test_existing_exact_commit_has_no_ref_write(self):
        head = self.proposal_commit()
        self.point_fork(head)
        r = self.runner()
        result = r.execute(True)
        self.assertEqual(result["head"], head)
        self.assertEqual(r.count("normal-proposal-push"), 0)
        self.assertEqual(r.count("create-pr"), 1)

    def test_executable_and_symlink_rejected(self):
        for mode in ("100755", "120000"):
            with self.subTest(mode=mode):
                head = self.proposal_commit(mode)
                # This is only the disposable bare fixture, disconnected from GitHub.
                git(self.fork, "update-ref", "-d", pub.REF)
                self.point_fork(head)
                r = self.runner()
                with self.assertRaisesRegex(pub.Stop, "non-executable regular file"):
                    r.execute(True)
                self.assertEqual(r.count("normal-proposal-push") + r.count("create-pr"), 0)
                self.assertEqual(r.ref(), head)

    def test_diverged_parent_rejected(self):
        tree = value(self.seed, "rev-parse", self.old + "^{tree}")
        side = value(self.seed, "commit-tree", tree, "-p", self.old, "-m", "divergent commit")
        head = self.proposal_commit(parent=side)
        self.point_fork(head)
        r = self.runner()
        with self.assertRaisesRegex(pub.Stop, "canonical history"):
            r.execute(True)
        self.assertEqual(r.ref(), head)
        self.assertEqual(r.count("normal-proposal-push") + r.count("create-pr"), 0)

    def test_mismatched_push_readback_stops_before_pr(self):
        self.point_fork(self.old)
        r = self.runner()
        r.lost_push = r.moved_after_push = True
        with self.assertRaisesRegex(pub.Stop, "outcome was not reconciled"):
            r.execute(True)
        self.assertEqual(r.count("normal-proposal-push"), 1)
        self.assertEqual(r.count("create-pr"), 0)

    def test_unlisted_creation_stops_without_retry(self):
        self.point_fork(self.proposal_commit())
        r = self.runner()
        r.lost_create = r.hide_created = True
        with self.assertRaisesRegex(pub.Stop, "unconfirmed/ambiguous"):
            r.execute(True)
        self.assertEqual(r.count("normal-proposal-push"), 0)
        self.assertEqual(r.count("create-pr"), 1)

    def test_existing_pr_recovery_is_verified_read_only(self):
        head = self.proposal_commit()
        self.point_fork(head)
        r = self.runner()
        r.existing = True
        result = r.execute(False, reconcile_pr=True)
        self.assertEqual(result["status"], "existing_proposal_pr_readback_verified")
        self.assertEqual(result["head"], head)
        self.assertEqual(result["canonical_base_used"], self.old)
        self.assertEqual(result["canonical_main_observed"], self.base)
        self.assertEqual(r.count("normal-proposal-push") + r.count("create-pr"), 0)
        self.assertEqual(r.count("local-proposal-commit"), 0)
        self.assertEqual(r.ref(), head)

    def test_unverified_recoveries_and_duplicate_publication_stop(self):
        self.point_fork(self.proposal_commit())
        for case in ("absent", "closed", "wrong_body", "null_body", "multiple", "standard_publish"):
            with self.subTest(case=case):
                r = self.runner()
                r.existing = case != "absent"
                if case in ("closed", "wrong_body", "null_body", "multiple"):
                    setattr(r, case, True)
                with self.assertRaises(pub.Stop):
                    if case == "standard_publish":
                        r.execute(True)
                    else:
                        r.execute(False, reconcile_pr=True)
                self.assertEqual(r.count("normal-proposal-push") + r.count("create-pr"), 0)

    def test_unreadable_local_ancestry_stops(self):
        r = self.runner()
        for code in (2, 124, 128):
            with self.subTest(code=code), patch.object(r, "git", return_value=(code, b"", b"")):
                with self.assertRaisesRegex(pub.Stop, "ancestry check failed"):
                    r.canonical_ancestor(self.old, self.base, "test")

    def test_normal_push_refuses_divergence_but_can_recreate_a_deleted_branch(self):
        self.point_fork(self.old)
        proposed = self.proposal_commit(parent=self.base)
        side = value(self.seed, "commit-tree", value(self.seed, "rev-parse", self.old + "^{tree}"),
                     "-p", self.old, "-m", "independent work")
        self.point_fork(side)
        rejected = git(self.seed, "push", "--no-follow-tags", self.fork.as_uri(),
                       proposed + ":" + pub.REF, check=False)
        self.assertNotEqual(rejected.returncode, 0)
        self.assertEqual(value(self.fork, "rev-parse", pub.REF), side)
        git(self.fork, "update-ref", "-d", pub.REF, side)
        self.point_fork(proposed)
        self.assertEqual(value(self.fork, "rev-parse", pub.REF), proposed)

    def test_200_null_is_not_an_absent_ref(self):
        r = self.runner()
        with patch.object(r, "api_data", return_value=(200, None)):
            with self.assertRaisesRegex(pub.Stop, "JSON null"):
                r.read_ref("test")
        with patch.object(r, "api_data", return_value=(404, {"message": "Not Found"})):
            self.assertIsNone(r.read_ref("test"))


if __name__ == "__main__":
    unittest.main()
