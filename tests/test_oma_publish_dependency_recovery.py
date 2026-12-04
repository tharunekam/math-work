"""Exercise the publisher's recovery of signed, dependency-rejected Green14 files."""

from contextlib import ExitStack
from copy import deepcopy
import hashlib
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from types import SimpleNamespace
from unittest import TestCase, mock

from tools import oma_publish as publisher


SUBMISSION = "7719e93de7a058b756cf5aac"
OTHER_SUBMISSION = "2" * 24
BRANCH = "oma/batch-20261203-041200-c20e"
OLD_HEAD = "3068e3a67b9dc1d8f3383aa8c026fce1603d7a2f"
BASE = "f6ec3c6df0c893033ce2e71a42890c0e9ee359bd"
CURRENT = "3" * 40
PARENT = "reductions/Green14.W_3_15.R1.lean"
TARGET = "Green14.W_3_15.R1.H2"
CHILD = f"reductions/{TARGET}.R1.lean"
SIBLING = "proofs/Green14.W_3_15.R1.H1.lean"
PARENT_BLOB = "5" * 40
SIGNATURE = "-----BEGIN SSH SIGNATURE-----\nfixture\n-----END SSH SIGNATURE-----"


def git_blob(raw):
    return hashlib.sha1(f"blob {len(raw)}\0".encode() + raw).hexdigest()


def fixture():
    source = b"import Mathlib\n"
    digest = hashlib.sha256(source).hexdigest()
    blob = git_blob(source)
    row = {
        "seq": 11232, "path": CHILD, "git_blob": blob, "sha256": digest,
        "target": TARGET, "reason": f"lint: unknown reduction target {TARGET}",
        "prerequisite": {"path": PARENT, "git_blob": PARENT_BLOB},
        "source": source, "digest": digest, "worker": None, "receipt_commit": CURRENT,
    }
    plan = {
        "schema_version": 1, "submission": SUBMISSION, "files": [row],
        "source_batch": {"branch": BRANCH, "head": OLD_HEAD, "base": BASE,
                         "files": {CHILD: blob, SIBLING: git_blob(b"sibling")}},
    }
    manifest = (
        f"lefttosolve submission v1\nhandle {publisher.OWNER}\nagent Codex\nmodel GPT-6\n"
        f"time 2026-12-03T15:34:07Z\nnonce {'1' * 32}\nconsent {publisher.SITE_CONSENT}\n"
        f"file {CHILD} {blob} {digest}\n"
    )
    receipt = {
        "seq": row["seq"], "handle": publisher.OWNER, "submission": SUBMISSION,
        "path": CHILD, "gitBlob": blob, "sha256": digest,
        "state": "rejected", "reason": row["reason"],
    }
    record = {
        "id": SUBMISSION, "handle": publisher.OWNER, "state": "live",
        "manifest": manifest, "signature": SIGNATURE, "receipts": [receipt], "rejected": [],
    }
    return plan, row, record


def canonical():
    return {"head": CURRENT, "files": {PARENT: PARENT_BLOB}}


class DependencyRecovery(TestCase):
    def test_only_the_bound_terminal_receipt_qualifies(self):
        plan, row, record = fixture()
        self.assertTrue(publisher.dependency_receipt_matches(record, row, plan))
        for key, value in [
            ("seq", row["seq"] + 1), ("submission", OTHER_SUBMISSION),
            ("handle", "another-author"), ("path", SIBLING), ("gitBlob", "0" * 40),
            ("sha256", "0" * 64), ("state", "queued"), ("state", "quarantined"),
            ("state", "landed"), ("reason", row["reason"] + ".other"),
            ("reason", "checker: proof failed"),
        ]:
            with self.subTest(field=key, value=value):
                changed = deepcopy(record)
                changed["receipts"][0][key] = value
                self.assertFalse(publisher.dependency_receipt_matches(changed, row, plan))
        for key, value in [
            ("id", OTHER_SUBMISSION), ("handle", "another-author"), ("state", "shadow"),
            ("manifest", record["manifest"].replace(row["git_blob"], "0" * 40)),
            ("signature", ""), ("receipts", []), ("receipts", record["receipts"] * 2),
        ]:
            with self.subTest(submission_field=key):
                changed = dict(record, **{key: value})
                self.assertFalse(publisher.dependency_receipt_matches(changed, row, plan))

    def test_child_waits_for_the_exact_parent_and_current_trusted_inputs(self):
        _, row, _ = fixture()
        self.assertTrue(publisher.dependency_parent_current(row, canonical()))
        snapshots = {
            "missing": {"files": {}},
            "different parent": {"files": {PARENT: "0" * 40}},
            "existing child": {"files": {PARENT: PARENT_BLOB, CHILD: row["git_blob"]}},
            "stale checker": {"checker_changes": ["reductions"]},
            "parent changed": {"changed_files": [PARENT]},
            "unknown reductions tree": {"unavailable_directories": {"reductions": "offline"}},
        }
        for label, overrides in snapshots.items():
            with self.subTest(snapshot=label):
                self.assertFalse(publisher.dependency_parent_current(row, canonical() | overrides))

    def test_restart_remembers_the_sender_of_each_matching_blob(self):
        _, row, original = fixture()
        binding = {"gitBlob": row["git_blob"], "sha256": row["sha256"]}
        with TemporaryDirectory() as temporary:
            state_dir = Path(temporary)
            next_record = deepcopy(original)
            next_record["id"] = OTHER_SUBMISSION
            next_record["receipts"] = []
            next_record["rejected"] = [{"path": CHILD, "reason": "already_received"}]
            by_id = {SUBMISSION: original, OTHER_SUBMISSION: next_record}
            for submission, record in by_id.items():
                directory = state_dir / "site-submissions" / submission
                directory.mkdir(parents=True)
                (directory / "index.json").write_text(json.dumps({
                    "submission": submission, "files": {CHILD: binding},
                }))
                (directory / "manifest").write_text(record["manifest"])
            def lookup(path):
                return 200, by_id[path.rsplit("/", 1)[1]]
            state = {}
            with mock.patch.object(publisher, "site_request", side_effect=lookup):
                active, historical = publisher.site_submissions(state_dir, state, False)
            self.assertFalse(active)
            self.assertIn((CHILD, row["git_blob"]), historical)
            expected = {(SUBMISSION, CHILD, row["git_blob"]), (OTHER_SUBMISSION, CHILD, row["git_blob"])}
            def origins():
                return {(item["submission"], item["path"], item["gitBlob"])
                        for item in state["site_receipt_origins"]}
            self.assertEqual(origins(), expected)
            state.clear()
            with mock.patch.object(publisher, "site_request", return_value=(503, {})):
                publisher.site_submissions(state_dir, state, False)
            self.assertEqual(origins(), expected)
            # A remote response binding an unexpected path cannot establish a new origin.
            mismatch = deepcopy(original)
            mismatch["receipts"][0]["path"] = SIBLING
            state.clear()
            with mock.patch.object(publisher, "site_request", return_value=(200, mismatch)):
                publisher.site_submissions(state_dir, state, False)
            self.assertEqual(origins(), expected)

    def test_original_batch_and_sibling_never_enter_the_unsigned_queue(self):
        plan, row, _ = fixture()
        sibling_source = b"sibling"
        candidates = [row, {
            "path": SIBLING, "source": sibling_source,
            "digest": hashlib.sha256(sibling_source).hexdigest(), "worker": None,
        }]
        original = dict(plan["source_batch"], status="ready", next_attempt=0, published=True)
        state = {"batches": {BRANCH: original}, "receipts": {}, "external_prs": {}}
        with TemporaryDirectory() as temporary, ExitStack() as stack:
            root = Path(temporary)
            args = SimpleNamespace(math_work=root, oma=root, dry_run=False, formal_conjectures=root,
                                   state_dir=root, site_key=None)
            def patch(name, **kwargs):
                return stack.enter_context(mock.patch.object(publisher, name, **kwargs))
            patch("load_dependency_recovery", return_value=plan)
            patch("fetch_context", return_value=(CURRENT, {"targets": {}}, canonical()))
            patch("load_starter_batches")
            patch("sync_fork_main", return_value={})
            patch("own_open_paths", return_value=set())
            patch("checked_worker_candidates", return_value=[])
            patch("archived_ready", return_value=candidates)
            patch("retired_ready", return_value=[])
            patch("earlier_paths", return_value={})
            fresh = patch("fresh_checks", return_value={})
            submit = patch("consider_batch", return_value=False)
            for batches in ({BRANCH: original}, {}):
                state["batches"] = batches
                publisher.publish(args, root / "state.json", state, priority_paths=lambda _: set())
                self.assertEqual(state["candidate_count"], 0)
            self.assertEqual(original["status"], "retired")
            submit.assert_not_called()
            fresh.assert_not_called()

    def exercise_recovery(self, *, checker_accepts=True, guard=None, active=False, consumed=False,
                          reserved=False, replay=None):
        plan, row, original = fixture()
        with TemporaryDirectory() as tmp, ExitStack() as stack:
            root = Path(tmp)
            args = SimpleNamespace(math_work=root, oma=root, state_dir=root, dry_run=False,
                                   formal_conjectures=root, site_key=root / "fixture.pub")
            limits = {"files": 200, "fileBytes": 524288, "totalBytes": 8388608,
                      "manifestBytes": 1048576, "bodyBytes": 16777216}
            site = {"directory": root, "key": args.site_key, "limits": limits}
            state = {"batches": {}, "receipts": {}, "external_prs": {}, "site_receipt_origins": []}
            if consumed:
                state["site_receipt_origins"].append({
                    "submission": OTHER_SUBMISSION, "path": CHILD, "gitBlob": row["git_blob"],
                })
            events = []
            if guard == "own open PR":
                state["batches"][BRANCH] = dict(plan["source_batch"], status="retired",
                                                pr=f"https://github.com/{publisher.UPSTREAM}/pull/12344")
            journals = {SUBMISSION: original}
            def journal(submission, record, binding):
                directory = root / "site-submissions" / submission
                directory.mkdir(parents=True)
                (directory / "index.json").write_text(json.dumps({
                    "submission": submission, "files": binding,
                }))
                (directory / "manifest").write_text(record["manifest"])
                (directory / "receipt.json").write_text(json.dumps(record))
            if replay:
                sibling_blob = git_blob(b"sibling")
                sibling_sha = hashlib.sha256(b"sibling").hexdigest()
                original["manifest"] += f"file {SIBLING} {sibling_blob} {sibling_sha}\n"
                original["receipts"].append({
                    "seq": 11233, "handle": publisher.OWNER, "submission": SUBMISSION,
                    "path": SIBLING, "gitBlob": sibling_blob, "sha256": sibling_sha, "state": "queued",
                })
                journal(SUBMISSION, original, {
                    CHILD: {"gitBlob": row["git_blob"], "sha256": row["sha256"]},
                    SIBLING: {"gitBlob": sibling_blob, "sha256": sibling_sha},
                })
                state["batches"][BRANCH] = dict(plan["source_batch"], status="site_tracked",
                                                next_attempt=0, published=True)
            def patch(name, **kwargs):
                return stack.enter_context(mock.patch.object(publisher, name, **kwargs))
            def site_lookup(path, data=None):
                self.assertIsNone(data)
                if path == "/api/submit":
                    return 200, {"mode": "live", "enabled": True, "receipts": {"open": True},
                                 "limits": limits}
                self.assertTrue(path.startswith("/api/submissions/"), path)
                return 200, journals[path.rsplit("/", 1)[1]]
            def check(oma, upstream, state_dir, formal, requested, receipts):
                requested = list(requested)
                if not requested:
                    return {}
                self.assertEqual(upstream["head"], CURRENT)
                self.assertEqual([(r["path"], r["source"], r["digest"]) for r in requested],
                                 [(CHILD, row["source"], row["sha256"])])
                events.append("check")
                return {CHILD: row} if checker_accepts else {}
            def latest(*unused, **kwargs):
                events.append("refresh")
                final = canonical()
                if guard == "parent changed":
                    final["files"][PARENT] = "0" * 40
                return final
            def prepare(oma, base, accepted, state_dir):
                self.assertEqual(base, CURRENT)
                self.assertEqual(set(accepted), {CHILD})
                return {"branch": "oma/batch-fresh", "base": base, "head": "7" * 40,
                        "files": {CHILD: row["git_blob"]}, "worker_sources": {},
                        "published": False, "status": "ready", "next_attempt": 0, "title": "fixture"}
            def signed(oma, batch, directory, key, limits):
                self.assertEqual(batch["files"], {CHILD: row["git_blob"]})
                events.append("signed")
                receipt = dict(original["receipts"][0], seq=12000, submission=OTHER_SUBMISSION, state="queued")
                record = dict(original, id=OTHER_SUBMISSION, receipts=[receipt], rejected=[])
                record["manifest"] = record["manifest"].split("file " + SIBLING)[0].replace("1" * 32, "2" * 32)
                if replay == "duplicate":
                    record.update(receipts=[], rejected=[{"path": CHILD, "reason": "already_received"}])
                if replay:
                    journals[OTHER_SUBMISSION] = record
                    journal(OTHER_SUBMISSION, record, {
                        CHILD: {"gitBlob": row["git_blob"], "sha256": row["sha256"]},
                    })
                return record
            patch("site_request", side_effect=site_lookup)
            patch("dependency_reserved_paths", return_value={CHILD} if reserved else set())
            patch("fetch_upstream", side_effect=latest)
            patch("fresh_checks", side_effect=check)
            patch("prepare_batch", side_effect=prepare)
            patch("existing_pr", return_value=None)
            patch("git_blob", return_value=row["source"])
            patch("check_batch_inputs", return_value=True)
            patch("tree", return_value={})
            patch("known_open_batch_paths", return_value=set())
            patch("own_open_paths", side_effect=lambda *args: (
                {CHILD} if guard == "own open PR" and "check" in events
                and not any(batch["branch"] == BRANCH for batch in args[3]) else set()))
            patch("earlier_paths", side_effect=lambda paths: (
                {CHILD: 12345} if guard == "earlier PR" and "check" in events else {}))
            patch("site_earliest", side_effect=lambda paths: (
                {CHILD} if guard == "live receipt" and "check" in events else set()))
            patch("worker_batch_authorized", return_value=True)
            patch("submit_site_batch", side_effect=signed)
            post_pr = patch("create_pr")
            if replay:
                patch("load_dependency_recovery", return_value=plan)
                patch("fetch_context", return_value=(CURRENT, {"targets": {}}, canonical()))
                patch("load_starter_batches")
                patch("sync_fork_main", return_value={})
                patch("checked_worker_candidates", return_value=[])
                patch("archived_ready", return_value=[row])
                patch("retired_ready", return_value=[])
                parent_state_file = root / "state.json"
                publisher.publish(args, parent_state_file, state, priority_paths=lambda _: set())
                self.assertEqual(events.count("signed"), 1)
                # The next process reads its persisted journal and the old batch record.
                publisher.write_json(parent_state_file, state)
                restarted = json.loads(parent_state_file.read_bytes())
                publisher.publish(args, parent_state_file, restarted, priority_paths=lambda _: set())
                self.assertEqual(set(restarted["batches"]), {BRANCH})
                self.assertEqual(restarted["batches"][BRANCH]["status"], "retired")
            else:
                patch("site_submissions", return_value=({CHILD} if active else set(), set()))
                publisher.recover_dependencies(
                    args, CURRENT, {"targets": {}}, canonical(), root / "state.json", state,
                    plan, site, {CHILD} if active else set(),
                )
                self.assertEqual(set(state["batches"]), {BRANCH} if guard == "own open PR" else set(),
                                 "only existing batches belong in the ordinary batch journal")
            post_pr.assert_not_called()
            return events

    def test_signed_wave_checks_the_child_then_refreshes_canonical_inputs(self):
        events = self.exercise_recovery()
        self.assertEqual(events.count("signed"), 1)
        self.assertEqual(events.count("check"), 1)
        self.assertIn("refresh", events[events.index("check") + 1:events.index("signed")])

    def test_a_checker_failure_or_late_competitor_prevents_signing(self):
        cases = [
            {"checker_accepts": False},
            {"guard": "parent changed"},
            {"guard": "earlier PR"},
            {"guard": "live receipt"},
            {"guard": "own open PR"},
        ]
        for case in cases:
            with self.subTest(case=case):
                events = self.exercise_recovery(**case)
                self.assertIn("check", events)
                self.assertNotIn("signed", events)

    def test_a_newer_attempt_or_an_active_path_prevents_another_check_and_send(self):
        for case in [{"consumed": True}, {"active": True}, {"reserved": True}]:
            with self.subTest(case=case):
                events = self.exercise_recovery(**case)
                self.assertNotIn("check", events)
                self.assertNotIn("signed", events)

    def test_publish_restart_consumes_either_new_receipt_or_confirmed_duplicate(self):
        for replay in ("queued", "duplicate"):
            with self.subTest(replay=replay):
                events = self.exercise_recovery(replay=replay)
                self.assertEqual(events.count("check"), 1)
                self.assertEqual(events.count("signed"), 1)

    def exercise_mixed_batch(self, status, *, open_pr=False, replacement=False):
        plan, row, _ = fixture()
        clean = "proofs/independent.lean"
        contents = {row["git_blob"]: row["source"], git_blob(b"independent"): b"independent"}
        child_blob = git_blob(b"other proof bytes") if replacement else row["git_blob"]
        other = {"branch": "oma/batch-earlier-wave", "head": "6" * 40, "base": BASE,
                 "files": {CHILD: child_blob, clean: git_blob(b"independent")},
                 "status": status, "next_attempt": 0, "published": False}
        with TemporaryDirectory() as temporary, ExitStack() as stack:
            root = Path(temporary)
            args = SimpleNamespace(math_work=root, oma=root, dry_run=False, formal_conjectures=root,
                                   state_dir=root, site_key=None)
            state = {"batches": {other["branch"]: other}, "receipts": {}, "external_prs": {}}
            def patch(name, **kwargs):
                return stack.enter_context(mock.patch.object(publisher, name, **kwargs))
            patch("load_dependency_recovery", return_value=plan)
            patch("fetch_context", return_value=(CURRENT, {"targets": {}}, canonical()))
            patch("load_starter_batches")
            patch("sync_fork_main", return_value={})
            patch("own_open_paths", return_value=set())
            patch("checked_worker_candidates", return_value=[])
            patch("archived_ready", return_value=[])
            patch("retired_ready", return_value=[])
            patch("earlier_paths", return_value={})
            patch("git", side_effect=lambda *argv: contents[argv[-1]])
            fresh = patch("fresh_checks", return_value={})
            pr = {"html_url": f"https://github.com/{publisher.UPSTREAM}/pull/12344",
                  "head": {"sha": other["head"]}, "state": "open"}
            patch("existing_pr", return_value=pr if open_pr else None)
            patch("fork_tip", return_value=other["head"])
            patch("check_batch_inputs", return_value=True)
            patch("tree", return_value={})
            patch("worker_batch_authorized", return_value=True)
            post = patch("create_pr", return_value=pr)
            publisher.publish(args, root / "state.json", state, priority_paths=lambda _: set())
            if replacement:
                post.assert_called_once()
                self.assertEqual(post.call_args.args[0]["files"][CHILD], child_blob)
            else:
                post.assert_not_called()
            if open_pr or replacement:
                self.assertEqual(other["status"], "open")
                fresh.assert_not_called()
            else:
                self.assertEqual([r["path"] for r in fresh.call_args.args[4]], [clean])

    def test_mixed_batches_recheck_only_unprotected_bytes_and_preserve_open_prs(self):
        for status in ("ready", "retry"):
            with self.subTest(prior_status=status):
                self.exercise_mixed_batch(status)
        self.exercise_mixed_batch("ready", open_pr=True)
        self.exercise_mixed_batch("ready", replacement=True)

    def test_intake_error_without_a_receipt_does_not_spend_the_retry(self):
        _, row, original = fixture()
        binding = {"gitBlob": row["git_blob"], "sha256": row["sha256"]}
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            directory = root / "site-submissions" / OTHER_SUBMISSION
            directory.mkdir(parents=True)
            (directory / "index.json").write_text(json.dumps({
                "submission": OTHER_SUBMISSION, "files": {CHILD: binding},
            }))
            (directory / "manifest").write_text(original["manifest"])
            record = dict(original, id=OTHER_SUBMISSION, receipts=[],
                          rejected=[{"path": CHILD, "reason": "temporary intake error"}])
            state = {}
            with mock.patch.object(publisher, "site_request", return_value=(200, record)):
                active, history = publisher.site_submissions(root, state, False)
            self.assertFalse(active)
            self.assertFalse(history)
            self.assertEqual(state["site_receipt_origins"], [])

    def test_unavailable_original_receipt_does_not_block_unrelated_ready_work(self):
        plan, row, _ = fixture()
        clean = "proofs/independent.lean"
        raw = b"independent"
        candidate = {"path": clean, "source": raw, "digest": hashlib.sha256(raw).hexdigest(), "worker": None}
        with TemporaryDirectory() as temporary, ExitStack() as stack:
            root = Path(temporary)
            args = SimpleNamespace(math_work=root, oma=root, dry_run=False, formal_conjectures=root,
                                   state_dir=root, site_key=root / "public-key")
            state = {"batches": {}, "receipts": {}, "external_prs": {}}
            def patch(name, **kwargs):
                return stack.enter_context(mock.patch.object(publisher, name, **kwargs))
            def api(path):
                if path == "/api/submissions/" + SUBMISSION:
                    return 503, {}
                self.assertEqual(path, "/api/submit")
                return 200, {"mode": "live", "enabled": True, "receipts": {"open": True}, "limits": {}}
            patch("site_request", side_effect=api)
            patch("load_dependency_recovery", return_value=plan)
            patch("fetch_context", return_value=(CURRENT, {"targets": {}}, canonical()))
            patch("load_starter_batches")
            patch("sync_fork_main", return_value={})
            patch("own_open_paths", return_value=set())
            patch("checked_worker_candidates", return_value=[])
            patch("archived_ready", return_value=[row, candidate])
            patch("retired_ready", return_value=[])
            patch("earlier_paths", return_value={})
            patch("site_earliest", return_value=set())
            fresh = patch("fresh_checks", return_value={})
            publisher.publish(args, root / "state.json", state, priority_paths=lambda _: set())
            self.assertEqual([r["path"] for r in fresh.call_args.args[4]], [clean])

    def test_reviewed_manifest_loads_all_exact_archived_sources_and_verdicts(self):
        root = Path(__file__).resolve().parents[1]
        plan = publisher.load_dependency_recovery(root, "HEAD")
        self.assertEqual(len(plan["files"]), 73)
        self.assertEqual(len(plan["source_batch"]["files"]), 76)
        self.assertEqual({row["seq"] for row in plan["files"]}, set(range(11177, 11250)))
