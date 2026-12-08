"""Coverage of publisher intake from numbered research workers."""

import json
from pathlib import Path
from unittest import TestCase, mock

from tools import oma_publish as publisher


class WorkerHandoffs(TestCase):
    def test_canonical_worker_names(self):
        for name in ("w01", "w09", "w10", "w11", "w72", "w108", "w1000"):
            with self.subTest(name=name):
                self.assertIsNotNone(publisher.WORKER.fullmatch(name))
        for name in ("w00", "w1", "w010", "w+11", "w１１", "w72-review", "w72/sub"):
            with self.subTest(name=name):
                self.assertIsNone(publisher.WORKER.fullmatch(name))

    def test_checked_high_numbered_worker_reaches_intake_only_with_handoff(self):
        target = "example.R1.H1"
        path = f"proofs/{target}.lean"
        proof = b"theorem example_result : True := True.intro\n"
        digest = publisher.sha256(proof)
        revision = "a" * 40
        folder = "research/math-fleet/workers/w108/runs/example"
        receipt_path = f"{folder}/verdict.json"
        official = {
            "verdict": "accepted", "proof_sha256": digest, "head_sha": revision,
            "verdict_ref": f"https://github.com/tharunekam/math-work/blob/{revision}/{receipt_path}",
        }
        review = {"verdict": "pass", "proof_sha256": digest, "reviewer_id": "w07"}
        entry = {"record": {"stage": "official_checked", "owner": "w108", "evidence": {
            "artifact": {"path": path, "proof_sha256": digest, "head_sha": revision},
            "official_local": official, "independent_review": review,
        }}}
        repository = Path("math-work")

        def collect():
            return list(publisher.checked_worker_candidates(repository, {"targets": {target: entry}}))

        with (mock.patch.object(publisher, "git_blob",
                                return_value=json.dumps({"file": path, "verdict": "accepted"}).encode()),
              mock.patch.object(publisher, "opted_in", return_value=True) as opted_in,
              mock.patch.object(publisher, "tree", return_value={f"{folder}/Proof.lean": "b" * 40}),
              mock.patch.object(publisher, "git", return_value=proof)):
            self.assertEqual(collect(), [{"path": path, "source": proof, "digest": digest,
                                         "worker": "w108", "folder": folder, "receipt_commit": revision}])
            opted_in.assert_called_once_with(repository, "w108", folder, path, digest)
            with mock.patch.dict(official, verdict="pending"):
                self.assertEqual(collect(), [])
            with mock.patch.dict(review, reviewer_id="w108"):
                self.assertEqual(collect(), [])
            with mock.patch.dict(entry, lease={"expires_at": "2999-01-01T00:00:00Z"}):
                self.assertEqual(collect(), [])
            opted_in.return_value = False
            self.assertEqual(collect(), [])

    def test_ready_archive_is_consumable_from_the_working_tree(self):
        repository = Path(__file__).resolve().parents[1]
        manifest = json.loads((repository / publisher.READY).read_bytes())

        def read_blob(repo, _revision, path):
            return (repo / path).read_bytes()

        with (mock.patch.object(publisher, "tree", return_value={publisher.READY: "present"}),
              mock.patch.object(publisher, "repo_json", return_value=manifest),
              mock.patch.object(publisher, "git_blob", side_effect=read_blob)):
            rows = list(publisher.archived_ready(repository, "working-tree"))

        self.assertEqual([row["path"] for row in rows], [entry["path"] for entry in manifest["files"]])
        grouped = {path: group for field in ("paired_submissions", "submission_groups")
                   for group in manifest.get(field, []) for path in group}
        self.assertEqual({row["path"]: row["paired_paths"] for row in rows if "paired_paths" in row}, grouped)
