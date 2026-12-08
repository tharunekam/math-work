"""Regression tests for filing order across other authors' batch PRs."""

from contextlib import ExitStack
import hashlib
import importlib.util
import json
from tempfile import TemporaryDirectory
from types import SimpleNamespace
from pathlib import Path
from unittest import TestCase, main, mock
from urllib.parse import parse_qs, urlsplit

module_path = Path(__file__).resolve().parents[1] / "tools" / "oma_publish.py"
spec = importlib.util.spec_from_file_location("oma_publish", module_path)
publisher = importlib.util.module_from_spec(spec)
spec.loader.exec_module(publisher)

LATIN = "proofs/LatinSquare.growthRateZn.R1.H1.lean"
A172125 = "proofs/oeis-a172125.R1.H1.lean"
A354457 = "proofs/oeis-a354457.lean"
LATIN_BATCH = """proofs/LatinSquare.growthRateZn.R1.H1.lean
proofs/mo-212890.lean
proofs/mo-265118.lean
proofs/mo-265125.lean
proofs/mo-392878.lean
proofs/mo-484810.lean
proofs/oeis-a002070.R1.H2.lean
proofs/oeis-a217564.R1.H1.lean
proofs/wp-sister-beiter-conjecture.R1.H3.lean""".splitlines()
OEIS_BATCH = """proofs/oeis-a060199.R1.H1.lean
proofs/oeis-a072342.R1.H1.lean
proofs/oeis-a085574.R1.H1.lean
proofs/oeis-a172125.R1.H1.lean
proofs/oeis-a185956.R1.H1.lean
proofs/oeis-a186189.R1.H1.lean
proofs/oeis-a203526.R1.H1.lean
proofs/oeis-a208243.R1.H1.lean
proofs/oeis-a209315.R1.H1.lean
proofs/oeis-a210444.R1.H1.lean
proofs/oeis-a218007.R1.H1.lean
proofs/oeis-a230224.R1.H1.lean
proofs/oeis-a236074.R1.H1.lean
proofs/oeis-a236358.R1.H1.lean
proofs/oeis-a236831.R1.H1.lean
proofs/oeis-a237168.R1.H1.lean
proofs/oeis-a253138.R1.H1.lean
proofs/oeis-a253809.R1.H1.lean
proofs/oeis-a287299.R1.H1.lean
proofs/oeis-a309655.R1.H1.lean""".splitlines()


def batch(number, paths, author, head, title="[batch] recovered results"):
    return {
        "id": f"pr-{number}", "number": number, "title": title, "state": "OPEN",
        "repository": {"nameWithOwner": publisher.UPSTREAM}, "baseRefName": "main",
        "author": {"login": author}, "baseRefOid": "f" * 40, "headRefOid": head,
        "createdAt": "2026-12-02T05:01:05Z", "updatedAt": "2026-12-03T06:00:00Z",
        "changedFiles": len(paths),
    }


def file_list(pr, paths):
    return dict(pr, files={"totalCount": len(paths), "pageInfo": {"hasNextPage": False},
                           "nodes": [{"path": path, "changeType": "ADDED"} for path in paths]})


def search_page(prs, total=None, more=False, cursor=None):
    return {"search": {"issueCount": len(prs) if total is None else total, "nodes": prs,
                       "pageInfo": {"hasNextPage": more, "endCursor": cursor}}}


class BatchPriority(TestCase):
    def setUp(self):
        recovery = mock.patch.object(publisher, "load_dependency_recovery", return_value=None)
        recovery.start()
        self.addCleanup(recovery.stop)
        self.latin = batch(183710, LATIN_BATCH, "IvanWest33", "bb55b7fcdfad713a2d1be13dddc6571d4efd3686",
                           "  [BATCH] 9 files: 5 MO direct proofs + 4 closing step proofs")
        self.oeis = batch(185742, OEIS_BATCH, "green-notes", "b49e8d83862ea50dabc67a4fcd2222a2a427fdba")

    def test_earlier_pr_lookup_can_include_the_owners_other_filing(self):
        upstream_owner = publisher.UPSTREAM.split("/", 1)[0]
        filings = {
            LATIN: [(11, publisher.OWNER), (19, "another-author")],
            A172125: [(12, upstream_owner), (21, publisher.OWNER)],
            A354457: [(4, publisher.OWNER)],
        }

        def pending(*args, **kwargs):
            excluded, = (arg.removeprefix("by=") for arg in args if arg.startswith("by="))
            rows = {}
            for path, entries in filings.items():
                eligible = [(pr, author) for pr, author in entries if author != excluded]
                if eligible:
                    pr, author = min(eligible)
                    rows[path] = {"pr": pr, "by": author}
            return SimpleNamespace(stdout=json.dumps({"earliest": rows}).encode())

        with mock.patch.object(publisher, "run", side_effect=pending) as request:
            self.assertEqual(publisher.earlier_paths(filings), {LATIN: 19, A172125: 12})
            self.assertEqual(request.call_count, 1)
            self.assertEqual(publisher.earlier_paths(filings, include_owner=True),
                             {LATIN: 11, A172125: 12, A354457: 4})

    def test_live_receipt_priority_includes_another_session_on_this_account(self):
        receipt = {"seq": 10, "handle": publisher.OWNER, "receivedAt": "2026-12-03T20:00:00Z"}
        with mock.patch.object(publisher, "site_request", return_value=(200, {
            "live": True, "earliest": {A354457: receipt},
        })) as request:
            self.assertEqual(publisher.site_earliest([A354457]), {A354457})
        self.assertEqual(parse_qs(urlsplit(request.call_args.args[0]).query), {
            "view": ["earliest"], "paths": [A354457],
        })

    def test_fork_sync_without_local_history_uses_a_server_verified_fast_forward(self):
        old, canonical, concurrent = (letter * 40 for letter in "abc")
        for observed, after in ((old, old), (old, canonical), (canonical, canonical), (concurrent, concurrent)):
            with self.subTest(observed=observed, after=after), ExitStack() as stack:
                stack.enter_context(mock.patch.object(publisher, "fork_main_tip", side_effect=[old, after]))
                stack.enter_context(mock.patch.object(publisher, "local_commit", return_value=False))
                api = stack.enter_context(mock.patch.object(
                    publisher, "gh_json", side_effect=publisher.Unavailable("response lost")))
                lookup = stack.enter_context(mock.patch.object(
                    publisher, "github_main_ref", return_value={"id": "fork-main", "target": {"oid": observed}}))
                graphql = stack.enter_context(mock.patch.object(
                    publisher, "publisher_graphql", side_effect=publisher.Unavailable("response lost")))
                git = stack.enter_context(mock.patch.object(publisher, "run"))
                result = publisher.sync_fork_main("fork", canonical, False)
            api.assert_called_once_with("--method", "PATCH", f"repos/{publisher.FORK}/git/refs/heads/main",
                                        "-f", f"sha={canonical}", "-F", "force=false")
            lookup.assert_called_once_with(publisher.FORK)
            if observed == old:
                graphql.assert_called_once()
                self.assertIn("force: false", graphql.call_args.args[0])
                self.assertEqual(graphql.call_args.kwargs, {"ref": "fork-main", "head": canonical})
            else:
                graphql.assert_not_called()
            git.assert_not_called()
            self.assertEqual(result, {"status": "current" if after == canonical else "retry",
                                      "head": after, "upstream": canonical})

    def test_metadata_snapshot_reconciles_current_proofs_and_changed_inputs(self):
        cached, canonical = "a" * 40, "b" * 40
        old_proofs, new_proofs, old_tools, new_tools = [char * 40 for char in "cdef"]
        old_tree = f"040000 tree {old_proofs}\tproofs\n040000 tree {old_tools}\ttools"
        root_id = "1" * 40
        new_proof = {"type": "blob", "mode": "100644", "sha": "2" * 40}
        for tools in (old_tools, new_tools):
            root = {"proofs": {"type": "tree", "sha": new_proofs}, "tools": {"type": "tree", "sha": tools}}
            with self.subTest(tools=tools), ExitStack() as stack:
                def patch(name, **kwargs):
                    return stack.enter_context(mock.patch.object(publisher, name, **kwargs))
                patch("checkout_commit", return_value=cached)
                patch("git_text", return_value=old_tree)
                patch("tree", return_value={LATIN: "3" * 40})
                patch("publisher_graphql", return_value={"repository": {"object": {
                    "oid": canonical, "tree": {"oid": root_id},
                }}})
                lookup = patch("github_tree", side_effect=[root, {Path(A354457).name: new_proof}])
                snapshot = publisher.upstream_tree_snapshot(None, canonical)
                self.assertEqual(snapshot["head"], cached)
                self.assertEqual(snapshot["canonical"], canonical)
                self.assertEqual(snapshot["files"], {A354457: new_proof["sha"]})
                self.assertEqual(snapshot["changed_files"], {LATIN, A354457})
                self.assertEqual(snapshot["checker_changes"], [] if tools == old_tools else ["tools"])
                self.assertEqual(lookup.call_args_list, [mock.call(root_id), mock.call(new_proofs)])

    def test_stale_checker_waits_even_when_live_handoff_has_no_earlier_filing(self):
        batch = {"branch": "oma/batch-old", "files": {LATIN: "1" * 40}, "status": "ready"}
        state = {"batches": {batch["branch"]: batch}, "receipts": {}}
        args = SimpleNamespace(math_work=None, oma=None, formal_conjectures=None, state_dir=None,
                               site_key=Path("registered-key.pub"), dry_run=False)
        upstream = {"head": "a" * 40, "canonical": "b" * 40, "files": {}, "checker_changes": ["statements"]}
        candidate = {"path": A354457, "source": b"checked proof", "digest": "e" * 64}
        with ExitStack() as stack:
            def patch(name, **kwargs):
                return stack.enter_context(mock.patch.object(publisher, name, **kwargs))
            patch("site_submissions", return_value=(set(), set()))
            patch("write_json")
            patch("site_request", return_value=(200, {"mode": "live", "enabled": True, "limits": {},
                                                     "receipts": {"open": True}}))
            patch("signed_checkout", return_value=None)
            patch("fetch_context", return_value=("main", {"targets": {}}, upstream))
            patch("load_starter_batches")
            sync = patch("sync_fork_main")
            patch("own_open_paths", return_value=set())
            patch("known_open_batch_paths", return_value=set())
            consider = patch("consider_batch", return_value=False)
            patch("checked_worker_candidates", return_value=[candidate])
            patch("archived_ready", return_value=[])
            patch("retired_ready", return_value=[])
            patch("recheck_candidates", return_value=[])
            patch("earlier_paths", return_value={})
            patch("site_earliest", return_value=set())
            check = patch("fresh_checks", return_value={})
            publisher.publish(args, None, state)
        sync.assert_not_called()
        self.assertFalse(consider.call_args.args[6])
        self.assertEqual(check.call_args.args[4], [])
        self.assertEqual(state["handoff_status"]["awaiting_git_checkout"], 1)

    def test_canonical_tree_rejects_an_incomplete_graphql_result(self):
        blob = "a" * 40
        payload = b"100644 proof.lean\0" + bytes.fromhex(blob)
        oid = hashlib.sha1(f"tree {len(payload)}\0".encode() + payload).hexdigest()
        obj = {"oid": oid, "entries": [{"name": "proof.lean", "type": "blob", "mode": 33188, "oid": blob}]}
        with mock.patch.object(publisher, "publisher_graphql", return_value={"repository": {"object": obj}}):
            self.assertEqual(publisher.github_tree(oid)["proof.lean"]["sha"], blob)
            obj["entries"] = []
            with self.assertRaisesRegex(publisher.Unavailable, "canonical object"):
                publisher.github_tree(oid)

    def test_unavailable_current_proof_tree_does_not_look_like_an_empty_tree(self):
        entry = {"branch": "oma/batch-test", "files": {A354457: "b" * 40}, "status": "ready"}
        snapshot = {"head": "a" * 40, "files": {}, "unavailable_directories": {"proofs": "HTTP 502"}}
        with mock.patch.object(publisher, "existing_pr") as check:
            self.assertFalse(publisher.consider_batch(None, None, snapshot, entry, None, {}, True))
        check.assert_not_called()
        self.assertEqual(entry["status"], "ready")

    def test_git_index_reads_changed_batches_and_rejects_partial_map(self):
        library = f"""
list_open_batches() {{ printf '183710 other 2026-12-02T00:00:00Z\\n' > "$1"; }}
build_open_paths() {{
    case $(cut -d' ' -f1 "$1") in
        183710) printf '{LATIN}\\t183710\\n' > "$2" ;;
        185742) printf '{A172125}\\t185742\\n' > "$2" ;;
        *) touch "$2.partial" ;;
    esac
}}
""".encode()
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "batch-index/.git").mkdir(parents=True)
            index = publisher.GitBatchPriority(root, "a" * 40, root)
            with mock.patch.object(publisher, "git_text", return_value=f"https://github.com/{publisher.UPSTREAM}.git"), \
                    mock.patch.object(publisher, "git_blob", return_value=library), \
                    mock.patch.object(publisher, "open_competing_batches", side_effect=[
                        publisher.Unavailable("initial query unavailable"), {185742: self.oeis}, {1: self.oeis},
                    ]) as listing:
                self.assertEqual(index.open_paths({}), {LATIN})
                listing.assert_called_once_with(updated_since="1970-01-01T00:00:00Z")
                self.assertEqual(index.open_paths({}), {LATIN, A172125})
                with self.assertRaises(publisher.Unavailable):
                    index.open_paths({})

    def test_prepared_batch_starts_ready(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            publisher.git(root, "init", "--quiet")
            publisher.git(root, "config", "user.name", "Publisher test")
            publisher.git(root, "config", "user.email", "test@example.com")
            publisher.git(root, "commit", "--quiet", "--allow-empty", "-m", "Test base")
            base = publisher.checkout_commit(root, "HEAD")
            raw = b"Lean source fixture\n"
            batch = publisher.prepare_batch(root, base, {A354457: {
                "worker": None, "digest": publisher.sha256(raw), "source": raw,
            }}, root)
            self.assertEqual(batch["status"], "ready")
            self.assertEqual(publisher.git_blob(root, batch["head"], A354457), raw)

    def test_check_budget_keeps_a_new_statement_with_its_proof(self):
        statement = "statements/mo-485909.lean"
        proof = "proofs/mo-485909.lean"
        pair = [statement, proof]
        available = [{"path": path, "paired_paths": pair} for path in reversed(pair)]
        older = [{"path": f"proofs/mo-{n}.lean"} for n in range(publisher.CHECKS_PER_RUN - 1)]
        def selected(requested, upstream=None):
            return [row["path"] for row in publisher.check_inputs(requested, upstream or {})]
        self.assertEqual(selected(available), pair)
        self.assertEqual(selected(available[:1]), [])
        self.assertEqual(selected(available[:1], {statement: "a" * 40}), [proof])
        self.assertEqual(selected(older + available), [row["path"] for row in older])

    def test_publisher_reports_incomplete_groups_as_waiting(self):
        pair = [LATIN, A172125]
        candidates = [
            {"path": path, "source": path.encode(), "digest": publisher.sha256(path.encode()), "paired_paths": pair}
            for path in pair
        ]
        state = {"batches": {}, "receipts": {}}
        args = SimpleNamespace(math_work=None, oma=None, state_dir=None, dry_run=True)
        upstream = {"head": "a" * 40, "files": {}}
        with ExitStack() as stack:
            def patch(name, **kwargs):
                return stack.enter_context(mock.patch.object(publisher, name, **kwargs))
            patch("fetch_context", return_value=("main", {"targets": {}}, upstream))
            patch("load_starter_batches")
            patch("load_verified_fork")
            patch("sync_fork_main")
            patch("own_open_paths", return_value=set())
            patch("checked_worker_candidates", return_value=[])
            patch("archived_ready", return_value=candidates)
            patch("retired_ready", return_value=[])
            earlier = patch("earlier_paths", return_value={LATIN: 123})
            publisher.publish(args, None, state, priority_paths=lambda _: set())
            self.assertEqual(state["handoff_status"]["awaiting_submission_group"], 1)
            self.assertEqual(state["handoff_status"]["ready_for_checker"], 0)
            earlier.return_value = {}
            publisher.publish(args, None, state, priority_paths=lambda _: set())
            self.assertEqual(state["handoff_status"]["awaiting_submission_group"], 0)
            self.assertEqual(state["handoff_status"]["ready_for_checker"], 2)

    def test_archive_keeps_four_leaves_with_their_reduction(self):
        parent = "reductions/mo-1234.R1.lean"
        children = [f"proofs/mo-1234.R1.H{i}.lean" for i in range(1, 5)]
        group = [parent, *children]
        manifest = {"files": [dict(path=p, source=p, sha256="x", receipt=p, receipt_sha256="y")
                              for p in reversed(group)], "submission_groups": [group]}
        def candidate(_, __, ___, path, *args):
            return {"path": path, "prerequisite_path": parent if path in children else None}
        with mock.patch.object(publisher, "tree", return_value={"present": True}), \
                mock.patch.object(publisher, "repo_json", return_value=manifest), \
                mock.patch.object(publisher, "archive_candidate", side_effect=candidate):
            rows = list(publisher.archived_ready(None, "main"))
        def selected(rows, upstream=None):
            return [row["path"] for row in publisher.check_inputs(rows, upstream or {})]
        self.assertEqual(selected(rows), group)
        self.assertEqual(selected(rows[1:]), [])
        self.assertEqual(selected(rows[:-1], {parent: "a" * 40}), children)
        older = [{"path": A172125}, {"path": A354457}]
        self.assertEqual(selected(older + rows), [A172125, A354457])

    def test_archive_rejects_oversized_missing_duplicate_and_overlapping_groups(self):
        paths = [f"proofs/mo-{n}.lean" for n in range(publisher.CHECKS_PER_RUN + 1)]
        bad = [{"paired_submissions": [paths[:3]]}, {"submission_groups": [paths]},
               {"submission_groups": [paths[:1]]}, {"submission_groups": [[paths[0], paths[0]]]},
               {"submission_groups": [[paths[0], "proofs/missing.lean"]]},
               {"paired_submissions": [paths[:2]], "submission_groups": [paths[1:4]]}]
        for groups in bad:
            with self.subTest(groups=groups), mock.patch.object(publisher, "tree", return_value={"present": True}), \
                    mock.patch.object(publisher, "repo_json", return_value={"files": [{"path": p} for p in paths], **groups}):
                with self.assertRaises(ValueError):
                    list(publisher.archived_ready(None, "main"))

    def test_missing_reduction_waits_for_canonical_or_a_staged_prerequisite(self):
        reduction = "reductions/mo-1234.R1.lean"
        proof = "proofs/mo-1234.R1.H3.lean"
        parent = {"path": reduction}
        child = {"path": proof, "prerequisite_path": reduction}
        self.assertEqual(list(publisher.check_inputs([child], {})), [])
        self.assertEqual(list(publisher.check_inputs([child], {reduction: "a" * 40})), [child])
        self.assertEqual(list(publisher.check_inputs([parent, child], {})), [parent, child])

    def test_legacy_missing_prerequisite_verdict_does_not_delay_a_landed_parent(self):
        reduction = "reductions/mo-1234.R1.lean"
        proof = "proofs/mo-1234.R1.H3.lean"
        row = {"path": proof, "prerequisite_path": reduction, "digest": "a" * 64}
        cached = {"status": "rejected", "next_attempt": 300}
        with TemporaryDirectory() as temporary, mock.patch.object(publisher.time, "time", return_value=100):
            state_dir = Path(temporary)
            receipts = state_dir / "receipts"
            receipts.mkdir()
            verdict = receipts / f"{row['digest']}.json"
            verdict.write_text(json.dumps({"file": proof, "verdict": "rejected", "missingPrerequisite": reduction}))
            self.assertFalse(publisher.retry_cooling_down(cached, row, state_dir))
            self.assertTrue(publisher.waiting_for_prerequisite(row, {}, set()))
            self.assertFalse(publisher.waiting_for_prerequisite(row, {reduction: "b" * 40}, set()))
            verdict.write_text(json.dumps({"file": proof, "verdict": "rejected", "errors": ["invalid declaration"]}))
            self.assertTrue(publisher.retry_cooling_down(cached, row, state_dir))

    def test_live_receipt_keeps_proof_out_of_the_pr_queue(self):
        submission = "1" * 24
        binding = {"gitBlob": "b" * 40, "sha256": "d" * 64}
        entry = {"submission": submission, "files": {A354457: binding}}
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            folder = root / "site-submissions" / submission
            folder.mkdir(parents=True)
            (folder / "manifest").write_text("checked fixture\n")
            (folder / "index.json").write_text(json.dumps(entry))
            receipt = {"id": submission, "handle": publisher.OWNER, "manifest": "checked fixture\n", "state": "live",
                       "receipts": [{"path": A354457, "state": "queued", **binding}]}
            state = {}
            with mock.patch.object(publisher, "site_request", return_value=(200, receipt)):
                active, historical = publisher.site_submissions(root, state, False)
            self.assertEqual(active, {A354457})
            self.assertEqual(historical, {(A354457, binding["gitBlob"])})
            self.assertEqual(state["site_submissions"][submission], {"queued": 1})
            self.assertEqual(json.loads((folder / "receipt.json").read_text()), receipt)

    def test_live_submission_uses_the_signed_route(self):
        entry = {"branch": "oma/batch-test", "head": "b" * 40, "base": "c" * 40,
                 "files": {A354457: "a" * 40}, "published": False, "status": "ready", "next_attempt": 0}
        site = {"directory": Path("."), "key": Path("fixture.pub"), "limits": {}}
        with ExitStack() as stack:
            def patch(name, **kwargs):
                return stack.enter_context(mock.patch.object(publisher, name, **kwargs))
            patch("existing_pr", return_value=None)
            patch("check_batch_inputs", return_value=True)
            patch("tree", return_value={})
            patch("earlier_paths", return_value={})
            patch("site_earliest", return_value=set())
            patch("worker_batch_authorized", return_value=True)
            fork = patch("fork_tip")
            pull = patch("create_pr")
            signed = patch("submit_site_batch", return_value={"state": "live"})
            self.assertTrue(publisher.consider_batch(None, None, {"head": entry["base"], "files": {}},
                                                     entry, None, {}, True, site=site))
        self.assertEqual(entry["status"], "site_tracked")
        signed.assert_called_once()
        fork.assert_not_called()
        pull.assert_not_called()

    def test_known_batch_hold_clears_after_pr_closure(self):
        hold = {"upstream": publisher.UPSTREAM, "files": {LATIN: [183710], A172125: [185742]}}
        states = {"repository": {"p183710": {"state": "OPEN", "baseRefName": "main"},
                                 "p185742": {"state": "CLOSED", "baseRefName": "main"}}}
        with mock.patch.object(publisher, "tree", return_value={publisher.BATCH_HOLDS: "a" * 40}), \
                mock.patch.object(publisher, "repo_json", return_value=hold), \
                mock.patch.object(publisher, "publisher_graphql",
                                  side_effect=[states, publisher.Unavailable("GitHub HTTP 502")]):
            self.assertEqual(publisher.known_open_batch_paths(None, "main"), {LATIN})
            self.assertEqual(publisher.known_open_batch_paths(None, "main"), {LATIN, A172125})

    def test_opaque_titles_both_batches_and_cache(self):
        self.assertEqual((len(LATIN_BATCH), len(OEIS_BATCH)), (9, 20))
        listing = search_page([self.latin, self.oeis])
        rows = {"p0": file_list(self.latin, LATIN_BATCH), "p1": file_list(self.oeis, OEIS_BATCH)}
        state = {}
        with mock.patch.object(publisher, "publisher_graphql", side_effect=[listing, rows, listing]) as api:
            paths = publisher.competing_batch_paths(state)
            self.assertEqual(paths, set(LATIN_BATCH + OEIS_BATCH))
            self.assertEqual(publisher.competing_batch_paths(state), paths)
            self.assertNotIn(A354457, paths)
            self.assertEqual(api.call_count, 3)

    def test_other_batch_by_same_owner_still_reserves_the_path(self):
        owned = dict(self.latin, author={"login": publisher.OWNER})
        with mock.patch.object(publisher, "publisher_graphql", side_effect=[
                search_page([owned]), {"p0": file_list(owned, LATIN_BATCH)}]):
            reserved = publisher.competing_batch_paths({})
        self.assertIn(LATIN, reserved)
        other = {"branch": "oma/another-batch", "head": "d" * 40, "files": {LATIN: "a" * 40},
                 "status": "ready", "next_attempt": 0}
        with mock.patch.object(publisher, "existing_pr", return_value=None), \
                mock.patch.object(publisher, "create_pr") as post:
            self.assertFalse(publisher.consider_batch(None, None, {"files": {}}, other, None, {}, True, reserved))
            self.assertEqual(other["status"], "overlapping_pr")
            post.assert_not_called()
        entry = {"branch": "oma/batch-ours", "head": "b" * 40, "files": {LATIN: "a" * 40}, "status": "ready"}
        own_pr = {"head": {"sha": entry["head"]}, "html_url": "https://example.test/pr/9", "state": "open"}
        with mock.patch.object(publisher, "existing_pr", return_value=own_pr), \
                mock.patch.object(publisher, "create_pr") as post:
            self.assertFalse(publisher.consider_batch(None, None, {"files": {}}, entry, None, {}, True, {LATIN}))
            self.assertEqual(entry["status"], "open")
            post.assert_not_called()

    def test_complete_search_and_large_window_split(self):
        start = dict(self.latin, createdAt="2026-12-01T00:00:00Z")
        older = [dict(start, number=i, id=f"row-{i}") for i in range(1000)]
        later = dict(self.oeis, number=1001, createdAt="2026-12-03T00:00:00Z")
        pages = [search_page(older[:100], 1001, True, "ignored")]
        for i in range(0, len(older), 100):
            pages.append(search_page(older[i:i + 100], 1000, i < 900, str(i) if i < 900 else None))
        pages.append(search_page([later]))
        with mock.patch.object(publisher, "publisher_graphql", side_effect=pages) as api:
            batches = publisher.open_competing_batches()
        self.assertEqual(len(batches), 1001)
        # Each child page can be complete even though a PR disappeared between
        # querying the root count and querying its two disjoint children.
        with mock.patch.object(publisher, "publisher_graphql", side_effect=[*pages[:-1], search_page([])]):
            with self.assertRaises(publisher.Unavailable):
                publisher.open_competing_batches()
        self.assertNotEqual(api.call_args_list[0].kwargs["filter"], api.call_args_list[1].kwargs["filter"])

    def test_incomplete_pagination_fails_closed(self):
        for pages in [[search_page([self.latin], 2)],
                      [search_page([self.latin], 2, True, "a"), search_page([self.latin], 2)],
                      [search_page([self.latin], 2, True, "a"), search_page([], 1)]]:
            with self.subTest(pages=len(pages)), mock.patch.object(publisher, "publisher_graphql", side_effect=pages):
                with self.assertRaises(publisher.Unavailable):
                    publisher.open_competing_batches()

    def test_file_count_and_changed_head_fail_closed(self):
        other_head = dict(self.latin, headRefOid="a" * 40)
        short = file_list(self.latin, LATIN_BATCH)
        short["files"]["nodes"].pop()
        for row in [short, file_list(other_head, LATIN_BATCH),
                    dict(file_list(self.latin, LATIN_BATCH), state="CLOSED"),
                    dict(file_list(self.latin, LATIN_BATCH), baseRefName="other")]:
            with self.subTest(row=row["headRefOid"]), mock.patch.object(
                    publisher, "publisher_graphql", side_effect=[search_page([self.latin]), {"p0": row}]):
                with self.assertRaises(publisher.Unavailable):
                    publisher.competing_batch_paths({})

    def test_deletions_and_renames_include_both_sides(self):
        pr = batch(123, ["proofs/new.lean", LATIN], "other", "a" * 40)
        row = file_list(pr, ["proofs/new.lean", LATIN])
        row["files"]["nodes"][0]["changeType"] = "RENAMED"
        row["files"]["nodes"][1]["changeType"] = "DELETED"
        rows = [{"status": "renamed", "filename": "proofs/new.lean", "previous_filename": A172125},
                {"status": "removed", "filename": LATIN}]
        with mock.patch.object(publisher, "publisher_graphql", side_effect=[search_page([pr]), {"p0": row}, {"node": pr}]), \
                mock.patch.object(publisher, "gh_json", return_value=[rows]):
            self.assertEqual(publisher.competing_batch_paths({}), {A172125, LATIN, "proofs/new.lean"})
        with mock.patch.object(publisher, "gh_json", return_value=[rows[:1]]):
            with self.assertRaises(publisher.Unavailable):
                publisher.rest_batch_files(pr)
        with mock.patch.object(publisher, "gh_json", return_value=[rows]), \
                mock.patch.object(publisher, "publisher_graphql", return_value={"node": dict(pr, headRefOid="c" * 40)}):
            with self.assertRaises(publisher.Unavailable):
                publisher.rest_batch_files(pr)

    def test_cache_revalidated_for_new_head_base_or_update(self):
        initial = file_list(self.latin, LATIN_BATCH)
        for change in [{"headRefOid": "d" * 40}, {"baseRefOid": "a" * 40},
                       {"updatedAt": "2026-12-03T08:31:01Z"}]:
            updated = dict(self.latin, **change)
            changed = file_list(updated, [A354457, *LATIN_BATCH[1:]])
            state = {}
            with self.subTest(change=change), mock.patch.object(publisher, "publisher_graphql", side_effect=[
                    search_page([self.latin]), {"p0": initial}, search_page([updated]), {"p0": changed}]):
                self.assertIn(LATIN, publisher.competing_batch_paths(state))
                paths = publisher.competing_batch_paths(state)
                self.assertNotIn(LATIN, paths)
                self.assertIn(A354457, paths)

    def test_incomplete_or_malformed_file_payload_defers(self):
        row = file_list(self.latin, LATIN_BATCH)
        row["files"] = None
        with mock.patch.object(publisher, "publisher_graphql", side_effect=[search_page([self.latin]), {"p0": row}]):
            with self.assertRaises(publisher.Unavailable):
                publisher.competing_batch_paths({})

    def test_rechecked_candidates_from_conflicting_starter_exclude_both_paths(self):
        paths = [f"proofs/clean-{n}.lean" for n in range(18)] + [LATIN, A172125, A354457]
        contents = {path: path.encode() for path in paths}
        blob = lambda data: hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest()
        files = {path: blob(raw) for path, raw in contents.items()}
        starter = {"branch": "oma/batch-old", "head": "b" * 40, "base": "c" * 40,
                   "files": files, "published": True, "status": "ready", "next_attempt": 0}
        state = {"batches": {}, "receipts": {}, "external_prs": {}}
        upstream = {"head": "c" * 40, "files": {}}
        args = SimpleNamespace(math_work=None, oma=None, formal_conjectures=None, state_dir=None, dry_run=False)
        with ExitStack() as stack:
            def patch(name, **kwargs):
                return stack.enter_context(mock.patch.object(publisher, name, **kwargs))
            patch("fetch_context", return_value=(None, {"targets": {}}, upstream))
            patch("load_starter_batches", side_effect=lambda *args: args[-1].update({starter["branch"]: starter}))
            patch("load_verified_fork")
            patch("sync_fork_main", return_value={})
            patch("own_open_paths", return_value=set())
            priority = patch("competing_batch_paths", return_value=set(LATIN_BATCH + OEIS_BATCH))
            patch("existing_pr", return_value=None)
            patch("checked_worker_candidates", return_value=[])
            patch("archived_ready", return_value=[])
            patch("retired_ready", return_value=[])
            patch("git", side_effect=lambda *argv: next(contents[k] for k, oid in files.items() if oid == argv[-1]))
            patch("earlier_paths", return_value={})
            fresh = patch("fresh_checks", return_value={})
            post = patch("create_pr")
            publisher.publish(args, None, state, priority_paths=priority)
        self.assertEqual(starter["status"], "overlapping_pr")
        self.assertEqual({r["path"] for r in fresh.call_args.args[4]}, set(paths) - {LATIN, A172125})
        post.assert_not_called()

    def test_late_competitor_after_fork_push_prevents_pr(self):
        entry = {"branch": "oma/batch-test", "head": "b" * 40, "base": "c" * 40,
                 "files": {A354457: "a" * 40}, "published": False, "status": "ready", "next_attempt": 0}
        with ExitStack() as stack:
            def patch(name, **kwargs):
                return stack.enter_context(mock.patch.object(publisher, name, **kwargs))
            patch("existing_pr", return_value=None)
            patch("fork_tip", side_effect=[None, entry["head"]])
            patch("check_batch_inputs", return_value=True)
            patch("tree", return_value={})
            patch("earlier_paths", return_value={})
            patch("worker_batch_authorized", return_value=True)
            push = patch("run")
            patch("competing_batch_paths", side_effect=[set(), {A354457}])
            post = patch("create_pr")
            publisher.consider_batch(None, None, {"head": entry["base"], "files": {}}, entry, None, {}, True)
        post.assert_not_called()
        push.assert_called_once()
        self.assertEqual(entry["status"], "overlapping_pr")

    def test_submission_gate_even_when_earliest_is_empty(self):
        other_proofs = {f"proofs/clean-{n}.lean" for n in range(18)}
        recovered = dict.fromkeys(other_proofs | {LATIN, A172125, A354457}, "a" * 40)
        for files, blocked in [(recovered, True), ({A354457: "a" * 40}, False)]:
            entry = {"branch": "oma/batch-test", "head": "b" * 40, "base": "c" * 40,
                     "files": files, "published": True, "status": "ready", "next_attempt": 0}
            accepted_pr = {"head": {"sha": entry["head"]}, "state": "open", "html_url": "https://example.com/pr/1"}
            with self.subTest(blocked=blocked), ExitStack() as stack:
                def patch(name, **kwargs):
                    return stack.enter_context(mock.patch.object(publisher, name, **kwargs))
                patch("existing_pr", return_value=None)
                patch("fork_tip", return_value=entry["head"])
                patch("check_batch_inputs", return_value=True)
                patch("tree", return_value={})
                patch("earlier_paths", return_value={})
                patch("worker_batch_authorized", return_value=True)
                patch("write_json")
                patch("competing_batch_paths", return_value=set(LATIN_BATCH + OEIS_BATCH))
                post = patch("create_pr", return_value=accepted_pr)
                result = publisher.consider_batch(None, None, {"head": entry["base"], "files": {}},
                                                  entry, None, {}, True)
                self.assertEqual(result, not blocked)
                self.assertEqual(post.call_count, int(not blocked))
                self.assertEqual(entry["status"], "overlapping_pr" if blocked else "open")


if __name__ == "__main__":
    main()
