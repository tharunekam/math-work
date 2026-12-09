import json
import unittest

from tools.agent_claims import git_blob, plan


HEAD = "a" * 40
CHECKPOINT = {"commit": "b" * 40, "path": "reports/proof-review.md"}
LEGACY = b'{"targets":{}}'
NOW = "2026-12-04T00:00:00Z"


class AgentClaimsTests(unittest.TestCase):
    def setUp(self):
        self.state = b'{"schema_version":1,"revision":0,"tasks":{}}\n'
        self.action = {"op": "claim", "track": "justin-sun", "task": "oeis-a280831",
                       "run_id": "sun-worker-a", "now": NOW}

    def apply(self, raw=None, **fields):
        if raw is None:
            raw = self.state
        return plan(raw, {**self.action, **fields}, HEAD, git_blob(raw),
                    legacy_raw=LEGACY, legacy_head=HEAD, legacy_blob=git_blob(LEGACY))

    def test_first_claim_fences_branch_and_blob(self):
        response = self.apply()
        self.assertTrue(response["changed"])
        self.assertEqual(HEAD, response["expected_head"])
        self.assertEqual(git_blob(self.state), response["expected_blob"])
        self.assertEqual(git_blob(response["content"].encode()), response["new_blob"])
        self.assertEqual("2026-12-04T01:30:00Z", response["expires_at"])
        self.assertEqual(1, response["generation"])

    def test_repeat_claim_is_idempotent_and_other_chat_is_busy(self):
        raw = self.apply()["content"].encode()
        self.assertEqual("owned", self.apply(raw)["status"])
        other = self.apply(raw, run_id="sun-worker-b")
        self.assertEqual("busy", other["status"])
        self.assertFalse(other["changed"])

    def test_successor_preserves_checkpoint_and_invalidates_previous_owner(self):
        raw = self.apply()["content"].encode()
        raw = self.apply(raw, op="heartbeat", generation=1, checkpoint=CHECKPOINT)["content"].encode()
        next_run = self.apply(raw, run_id="sun-worker-b", now="2026-12-04T01:30:00Z")
        self.assertEqual(2, next_run["generation"])
        self.assertEqual(CHECKPOINT, next_run["checkpoint"])
        with self.assertRaisesRegex(ValueError, "does not hold"):
            self.apply(next_run["content"].encode(), op="release", generation=1,
                       now="2026-12-04T01:31:00Z")

    def test_release_allows_immediate_resume(self):
        raw = self.apply()["content"].encode()
        released = self.apply(raw, op="release", generation=1, checkpoint=CHECKPOINT)
        self.assertIsNone(released["expires_at"])
        resumed = self.apply(released["content"].encode(), run_id="sun-worker-b")
        self.assertEqual(2, resumed["generation"])
        self.assertEqual(CHECKPOINT, resumed["checkpoint"])

    def test_completion_requires_evidence_and_prevents_duplicate_claims(self):
        raw = self.apply()["content"].encode()
        with self.assertRaisesRegex(ValueError, "immutable checkpoint"):
            self.apply(raw, op="complete", generation=1)
        ready = self.apply(raw, op="ready", generation=1, checkpoint=CHECKPOINT)["content"].encode()
        claimed = self.apply(ready)["content"].encode()
        submitted = self.apply(claimed, op="submit", generation=2,
                               url="https://github.com/tharunekam/math-work/pull/57")["content"].encode()
        claimed = self.apply(submitted)["content"].encode()
        finished = self.apply(claimed, op="complete", generation=3,
                              url="https://github.com/tharunekam/math-work/commit/" + "b" * 40)
        response = self.apply(finished["content"].encode(), run_id="sun-worker-b")
        self.assertEqual("completed", response["status"])
        self.assertEqual(CHECKPOINT, response["checkpoint"])

    def test_cleanup_claim_is_independent_and_catalog_role_is_rejected(self):
        raw = self.apply()["content"].encode()
        cleanup = self.apply(raw, track="cleanup", run_id="cleanup-a")
        self.assertTrue(cleanup["changed"])
        self.assertEqual(2, len(json.loads(cleanup["content"])["tasks"]))

    def test_registry_binding_rejects_mismatched_snapshot(self):
        with self.assertRaisesRegex(ValueError, "snapshot"):
            plan(self.state + b" ", self.action, HEAD, git_blob(self.state))

    def test_mutable_checkpoint_reference_is_rejected(self):
        raw = self.apply()["content"].encode()
        with self.assertRaisesRegex(ValueError, "checkpoint commit"):
            self.apply(raw, op="release", generation=1,
                       checkpoint={"commit": "main", "path": CHECKPOINT["path"]})

    def test_active_lease_prevents_a_same_name_run_with_wrong_generation(self):
        raw = self.apply()["content"].encode()
        with self.assertRaisesRegex(ValueError, "supplied generation"):
            self.apply(raw, op="heartbeat", generation=2)


    def test_existing_work_blocks_starting_another_problem(self):
        raw = self.apply()["content"].encode()
        result = self.apply(raw, task="a-new-problem", run_id="sun-worker-b")
        self.assertFalse(result["changed"])
        self.assertEqual("finish_existing_work", result["status"])
        self.assertEqual("justin-sun:oeis-a280831", result["earlier_tasks"][0]["task"])

    def test_recorded_blocker_allows_other_work_and_explicit_resume(self):
        raw = self.apply()["content"].encode()
        blocked = self.apply(raw, op="block", generation=1, checkpoint=CHECKPOINT,
                             reason="Waiting on the source statement")["content"].encode()
        self.assertEqual("blocked", self.apply(blocked)["status"])
        self.assertTrue(self.apply(blocked, task="a-new-problem")["changed"])
        result = self.apply(blocked, run_id="sun-worker-b", reason="Source statement received")
        self.assertEqual(2, result["generation"])
        self.assertEqual("work", result["phase"])

    def test_catalog_handoff_keeps_case_and_respects_legacy_lease(self):
        target = "Erdos1052.erdos_1052.R1.H2"
        action = {**self.action, "track": "lefttosolve", "task": target}
        holder = json.dumps({"targets": {target: {"lease": {"expires_at": "2026-12-04T01:00:00Z"}}}}).encode()
        response = plan(self.state, action, HEAD, git_blob(self.state), legacy_raw=holder,
                        legacy_head=HEAD, legacy_blob=git_blob(holder))
        self.assertEqual("legacy_owned", response["status"])
        self.assertEqual(f"lefttosolve:{target}", response["task"])
        self.assertFalse(response["changed"])

    def test_catalog_acceptance_requires_exact_verified_hash_and_canonical_merge(self):
        task = {"track": "lefttosolve", "task": "Erdos1052.erdos_1052.R1.H2"}
        digest = "c" * 64
        raw = self.apply(**task)["content"].encode()
        ready = self.apply(raw, **task, op="ready", generation=1, checkpoint=CHECKPOINT,
                          proof_sha256=digest)["content"].encode()
        claimed = self.apply(ready, **task)["content"].encode()
        receipt = "https://lefttosolve.com/api/submissions/" + "d" * 24
        submitted = self.apply(claimed, **task, op="submit", generation=2,
                               url=receipt)["content"].encode()
        claimed = self.apply(submitted, **task)["content"].encode()
        merge = "d" * 40
        evidence = {"op": "complete", "generation": 3, "merge_commit": merge,
                    "url": f"https://github.com/lefttosolve2/open-math-agents/commit/{merge}"}
        with self.assertRaisesRegex(ValueError, "verified source"):
            self.apply(claimed, **task, **evidence, proof_sha256="e" * 64)
        result = self.apply(claimed, **task, **evidence, proof_sha256=digest)
        self.assertEqual("complete", result["phase"])


    def test_legacy_acceptance_allows_only_followthrough_of_a_submitted_proof(self):
        target = "Erdos1052.erdos_1052.R1.H2"
        task = {"track": "lefttosolve", "task": target}
        digest = "c" * 64
        raw = self.apply(**task)["content"].encode()
        ready = self.apply(raw, **task, op="ready", generation=1, checkpoint=CHECKPOINT,
                           proof_sha256=digest)["content"].encode()
        claimed = self.apply(ready, **task)["content"].encode()
        submitted = self.apply(
            claimed, **task, op="submit", generation=2,
            url="https://lefttosolve.com/api/submissions/" + "d" * 24,
        )["content"].encode()
        legacy = json.dumps({"targets": {target: {"record": {"stage": "accepted"}}}}).encode()

        def reconcile(state, **fields):
            action = {**self.action, **task, **fields}
            return plan(state, action, HEAD, git_blob(state), legacy_raw=legacy,
                        legacy_head=HEAD, legacy_blob=git_blob(legacy))

        self.assertEqual("legacy_accepted", reconcile(self.state)["status"])
        held = reconcile(submitted)
        self.assertEqual("claim", held["status"])
        claimed = held["content"].encode()
        self.assertEqual("legacy_accepted", reconcile(claimed, op="rework", generation=3)["status"])
        merge = "e" * 40
        evidence = {"op": "complete", "generation": 3, "merge_commit": merge,
                    "url": f"https://github.com/lefttosolve2/open-math-agents/commit/{merge}"}
        with self.assertRaisesRegex(ValueError, "verified source"):
            reconcile(claimed, **evidence, proof_sha256="f" * 64)
        result = reconcile(claimed, **evidence, proof_sha256=digest)
        self.assertEqual("complete", result["phase"])

    def test_claim_next_takes_the_ready_handoff_first(self):
        raw = self.apply()["content"].encode()
        raw = self.apply(raw, op="release", generation=1)["content"].encode()
        state = json.loads(raw)
        state["tasks"]["justin-sun:verified"] = {
            **state["tasks"]["justin-sun:oeis-a280831"], "phase": "ready"}
        result = self.apply(json.dumps(state).encode(), op="claim_next", run_id="sun-worker-b")
        self.assertEqual("justin-sun:verified", result["task"])
        self.assertTrue(result["changed"])


if __name__ == "__main__":
    unittest.main()
