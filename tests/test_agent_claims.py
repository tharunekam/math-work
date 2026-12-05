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


    def test_uncheckpointed_imported_claim_remains_owned_and_accepts_first_checkpoint(self):
        state = json.loads(self.apply()["content"])
        del state["tasks"]["justin-sun:oeis-a280831"]["checkpoint"]
        raw = json.dumps(state).encode()

        scan = self.apply(raw, task="a-new-problem", run_id="sun-worker-b")
        self.assertEqual("finish_existing_work", scan["status"])
        self.assertTrue(scan["earlier_tasks"][0]["owned"])
        self.assertIsNone(scan["earlier_tasks"][0]["checkpoint"])
        self.assertFalse(scan["changed"])
        self.assertEqual("busy", self.apply(raw, run_id="sun-worker-b")["status"])
        with self.assertRaisesRegex(ValueError, "checkpoint"):
            self.apply(raw, op="ready", generation=1)
        support = self.apply(raw, op="offer_support", generation=1, scope="first-review",
                             deliverable="Review the first proof.", checkpoint=CHECKPOINT)
        self.assertTrue(support["changed"])
        beat = self.apply(raw, op="heartbeat", generation=1, checkpoint=CHECKPOINT)
        self.assertEqual(CHECKPOINT, beat["checkpoint"])
        self.assertEqual(1, beat["generation"])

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
        next_action = {**action, "op": "claim_next"}
        response = plan(self.state, next_action, HEAD, git_blob(self.state), legacy_raw=holder,
                        legacy_head=HEAD, legacy_blob=git_blob(holder))
        self.assertEqual("support_active", response["status"])
        self.assertEqual(f"lefttosolve:{target}", response["earlier_tasks"][0]["task"])
        self.assertTrue(response["earlier_tasks"][0]["legacy"])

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
        pending = self.apply(submitted, track="lefttosolve", op="claim_next")
        self.assertEqual("queue_clear", pending["status"])
        self.assertEqual(f"lefttosolve:{target}", pending["delivery_followups"][0]["task"])
        legacy = json.dumps({"targets": {target: {"record": {"stage": "accepted"}}}}).encode()

        def reconcile(state, **fields):
            action = {**self.action, **task, **fields}
            return plan(state, action, HEAD, git_blob(state), legacy_raw=legacy,
                        legacy_head=HEAD, legacy_blob=git_blob(legacy))

        self.assertEqual("legacy_accepted", reconcile(self.state)["status"])
        held = reconcile(submitted, op="claim_next")
        self.assertEqual("claim", held["status"])
        self.assertEqual(f"lefttosolve:{target}", held["task"])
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

    def test_support_offer_is_fenced_to_the_parent_owner_and_exact_input(self):
        raw = self.apply()["content"].encode()
        request = {"op": "offer_support", "generation": 1, "scope": "source-review",
                   "deliverable": "Compare the statement to the primary source.", "checkpoint": CHECKPOINT}
        with self.assertRaisesRegex(ValueError, "does not hold"):
            self.apply(raw, **request, run_id="sun-worker-b")
        with self.assertRaisesRegex(ValueError, "does not hold"):
            self.apply(raw, **{**request, "generation": 2})
        offer = self.apply(raw, **request)
        offered = offer["content"].encode()
        replay = self.apply(offered, **request)
        self.assertEqual("support_exists", replay["status"])
        self.assertEqual(offer["task"], replay["task"])
        self.assertFalse(replay["changed"])
        with self.assertRaisesRegex(ValueError, "different deliverable or input"):
            self.apply(offered, **{**request, "checkpoint": {**CHECKPOINT, "commit": "e" * 40}})
        with self.assertRaisesRegex(ValueError, "offered by the parent"):
            self.apply(raw, track="cleanup", task=offer["task"].split(":")[1], run_id="cleanup-a")

    def test_concurrent_helpers_replan_to_distinct_support_and_keep_parent_ownership(self):
        raw = self.apply()["content"].encode()
        parent = json.loads(raw)["tasks"]["justin-sun:oeis-a280831"]
        offers = set()
        for index in range(12):
            offered = self.apply(raw, op="offer_support", generation=1, scope=f"check-case-{index}",
                                 deliverable=f"Verify case {index} of the saved proof.", checkpoint=CHECKPOINT)
            offers.add(offered["task"])
            raw = offered["content"].encode()

        claims = []
        contender = self.apply(raw, op="claim_next", track="cleanup", run_id="helper-1")
        for index in range(12):
            track = "cleanup" if index % 2 else "justin-sun"
            run_id = f"helper-{index}"
            claimed = self.apply(raw, op="claim_next", track=track, run_id=run_id)
            self.assertEqual("claim", claimed["status"])
            self.assertEqual("justin-sun:oeis-a280831", claimed["support"]["parent"])
            self.assertEqual(CHECKPOINT, claimed["support"]["input"])
            if index == 0:
                self.assertEqual(contender["task"], claimed["task"])
                self.assertEqual(contender["expected_blob"], claimed["expected_blob"])
            elif index == 1:
                self.assertNotEqual(contender["task"], claimed["task"])
                self.assertNotEqual(contender["expected_blob"], claimed["expected_blob"])
            claims.append(claimed["task"])
            raw = claimed["content"].encode()
        self.assertEqual(offers, set(claims))
        self.assertEqual(12, len(set(claims)))
        self.assertEqual(parent, json.loads(raw)["tasks"]["justin-sun:oeis-a280831"])

        next_run = self.apply(raw, op="claim_next", run_id="new-helper")
        self.assertEqual("support_active", next_run["status"])
        self.assertFalse(next_run["changed"])
        resumed = self.apply(raw, op="claim_next", run_id="helper-0")
        self.assertEqual("finish_your_current_task", resumed["status"])
        self.assertEqual(claims[0], resumed["task"])

        task = claims[0].split(":")[1]
        finished = self.apply(raw, op="complete", track="cleanup", task=task, run_id="helper-0",
                              generation=1, checkpoint=CHECKPOINT,
                              url="https://github.com/tharunekam/math-work/commit/" + CHECKPOINT["commit"])
        self.assertEqual("complete", finished["phase"])
        self.assertEqual(parent, json.loads(finished["content"])["tasks"]["justin-sun:oeis-a280831"])

    def test_cleanup_redirects_to_older_math_tasks_when_no_scope_is_open(self):
        raw = self.apply()["content"].encode()
        redirect = self.apply(raw, op="claim_next", track="cleanup", run_id="helper-b")
        self.assertEqual("support_active", redirect["status"])
        self.assertFalse(redirect["changed"])
        self.assertEqual("justin-sun:oeis-a280831", redirect["earlier_tasks"][0]["task"])
        self.assertEqual("sun-worker-a", redirect["earlier_tasks"][0]["run_id"])

    def test_claim_next_ranks_a_support_offer_at_the_age_of_its_parent(self):
        raw = self.apply()["content"].encode()
        offer = self.apply(raw, op="offer_support", generation=1, scope="proof-step-review",
                           deliverable="Review the induction step.", checkpoint=CHECKPOINT,
                           now="2026-12-04T00:15:00Z")
        state = json.loads(offer["content"])
        state["tasks"]["justin-sun:later-problem"] = {
            **state["tasks"]["justin-sun:oeis-a280831"], "expires_at": None,
            "opened_at": "2026-12-03T19:05:00-05:00",
        }
        picked = self.apply(json.dumps(state).encode(), op="claim_next", run_id="sun-worker-c",
                            now="2026-12-04T00:20:00Z")
        self.assertEqual(offer["task"], picked["task"])

    def test_completed_parent_removes_its_unused_support_from_routing(self):
        raw = self.apply(track="cleanup")["content"].encode()
        offer = self.apply(raw, track="cleanup", op="offer_support", generation=1, scope="review",
                           deliverable="Review the repair.", checkpoint=CHECKPOINT)
        completed = self.apply(offer["content"].encode(), track="cleanup", op="complete", generation=1,
                               checkpoint=CHECKPOINT, url="https://github.com/tharunekam/math-work/pull/201")
        raw = completed["content"].encode()
        claim = self.apply(raw, track="cleanup", run_id="cleanup-b", task=offer["task"].split(":")[1])
        self.assertEqual("parent_closed", claim["status"])
        self.assertEqual("queue_clear", self.apply(raw, op="claim_next", track="cleanup",
                                                   run_id="cleanup-b")["status"])


if __name__ == "__main__":
    unittest.main()
