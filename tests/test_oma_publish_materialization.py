"""Publish a batch against a partial clone without downloading unrelated source blobs."""

from hashlib import sha256
from pathlib import Path
import subprocess
import tempfile
from unittest import TestCase

from tools import oma_publish as publisher


class MaterializePartialClone(TestCase):
    def test_missing_inherited_blobs_do_not_stop_the_checked_batch(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            upstream = root / "upstream"
            checkout = root / "checkout.git"
            subprocess.run(["git", "init", "--quiet", "-b", "main", str(upstream)], check=True)
            publisher.git(upstream, "config", "user.name", "Publisher test")
            publisher.git(upstream, "config", "user.email", "test@example.invalid")
            publisher.git(upstream, "config", "uploadpack.allowFilter", "true")
            (upstream / "README.md").write_text("An inherited file absent from the partial clone.\n")
            publisher.git(upstream, "add", "README.md")
            publisher.git(upstream, "commit", "--quiet", "-m", "Create fixture base")
            base = publisher.git_text(upstream, "rev-parse", "HEAD")
            inherited = publisher.git_text(upstream, "rev-parse", "HEAD:README.md")
            subprocess.run(["git", "clone", "--quiet", "--bare", "--filter=blob:none",
                            upstream.as_uri(), str(checkout)], check=True)
            publisher.git(checkout, "config", "user.name", "Publisher test")
            publisher.git(checkout, "config", "user.email", "test@example.invalid")
            # The origin is a private temporary fixture. Make hydration impossible
            # even on versions of Git without GIT_NO_LAZY_FETCH.
            upstream.rename(root / "offline-origin")
            lookup = subprocess.run(["git", "-C", str(checkout), "cat-file", "-e", inherited],
                                    stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
            self.assertNotEqual(lookup.returncode, 0)

            path = "proofs/Example.lean"
            raw = b"theorem example_proof : True := trivial\n"
            accepted = {path: {"source": raw, "digest": sha256(raw).hexdigest(), "worker": None}}
            result = publisher.prepare_batch(checkout, base, accepted, root)

            self.assertEqual(publisher.git_text(checkout, "rev-parse", result["head"] + "^"), base)
            self.assertEqual(publisher.git_text(checkout, "rev-parse", result["head"] + ":README.md"), inherited)
            self.assertEqual(publisher.git(checkout, "cat-file", "blob", result["files"][path]), raw)
            self.assertEqual(publisher.batch_diff(checkout, base, result["head"]), result["files"])
