"""Exercise the publisher's old-head recovery using only disposable local Git repos."""

import contextlib
import io
import os
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

import publish_proposal as publisher


def git(directory, *args, check=True):
    return subprocess.run(["git", "-C", str(directory), *args], check=check,
                          capture_output=True, text=True, timeout=30)


class GitAncestryTest(unittest.TestCase):
    def test_existing_canonical_ancestor(self):
        # Clear inherited Git config, hooks, credential helpers, and all network transports.
        env = {
            "PATH": os.environ["PATH"], "LC_ALL": "C", "GIT_ALLOW_PROTOCOL": "file",
            "GIT_CONFIG_NOSYSTEM": "1", "GIT_CONFIG_GLOBAL": os.devnull,
            "GIT_AUTHOR_NAME": "Offline Test", "GIT_AUTHOR_EMAIL": "test@example.invalid",
            "GIT_COMMITTER_NAME": "Offline Test", "GIT_COMMITTER_EMAIL": "test@example.invalid",
        }
        with tempfile.TemporaryDirectory() as tmp, patch.dict(os.environ, env, clear=True):
            root = Path(tmp)
            canonical = root / "canonical"
            fork = root / "fork.git"
            git(root, "init", "-b", "main", str(canonical))
            git(root, "init", "--bare", str(fork))
            for repo in (canonical, fork):
                git(repo, "config", "uploadpack.allowFilter", "true")
            for i in range(7):
                git(canonical, "commit", "--allow-empty", "-m", str(i))
            base = git(canonical, "rev-parse", "main").stdout.strip()
            old = git(canonical, "rev-parse", "main~5").stdout.strip()
            git(canonical, "push", fork.as_uri(), old + ":" + publisher.REF)

            for shallow in (True, False):
                with self.subTest(shallow=shallow):
                    run_dir = root / ("old-depth-one" if shallow else "publisher")
                    run_dir.mkdir()
                    runner = publisher.Runner(run_dir)
                    if shallow:
                        git(root, "clone", "--filter=blob:none", "--depth=1", "--single-branch",
                            "--branch", "main", "--origin", "upstream", "--no-checkout",
                            canonical.as_uri(), str(runner.worktree))
                    else:
                        with contextlib.redirect_stdout(io.StringIO()):
                            runner.clone_canonical(canonical.as_uri())
                    tree = runner.worktree
                    git(tree, "sparse-checkout", "set", "--no-cone", "/content/proposals/")
                    git(tree, "checkout", "--detach", "refs/remotes/upstream/main")
                    git(tree, "remote", "add", "fork", fork.as_uri())
                    with patch.object(runner, "canonical_ancestor", return_value=True) as compare:
                        with contextlib.redirect_stdout(io.StringIO()):
                            kind = runner.classify_existing_branch(old, base, b"")
                        compare.assert_called_once_with(old, base, "clean-branch-base-ancestry")
                    self.assertEqual(kind, ("clean_canonical_base", old))
                    self.assertEqual(git(tree, "merge-base", "--is-ancestor", old, base,
                                         check=False).returncode, int(shallow))

                    proposal = tree / publisher.PROPOSAL_PATH
                    proposal.parent.mkdir(parents=True, exist_ok=True)
                    proposal.write_bytes((publisher.PACKAGE / "mo-474969.json").read_bytes())
                    git(tree, "add", "--", publisher.PROPOSAL_PATH)
                    git(tree, "commit", "-m", publisher.TITLE)
                    head = git(tree, "rev-parse", "HEAD").stdout.strip()
                    blob = git(tree, "rev-parse", "HEAD:" + publisher.PROPOSAL_PATH).stdout.strip()
                    self.assertEqual(blob, publisher.PROPOSAL_BLOB)
                    push = git(tree, "push", "--porcelain", "fork", head + ":" + publisher.REF,
                               check=False)
                    if shallow:
                        self.assertNotEqual(push.returncode, 0)
                        self.assertIn("non-fast-forward", push.stdout + push.stderr)
                    else:
                        self.assertEqual(push.returncode, 0, push.stderr)
                    self.assertEqual(git(fork, "rev-parse", publisher.REF).stdout.strip(),
                                     old if shallow else head)


if __name__ == "__main__":
    unittest.main()
