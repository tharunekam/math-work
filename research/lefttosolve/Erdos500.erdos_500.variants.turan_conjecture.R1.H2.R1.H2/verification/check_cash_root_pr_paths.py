"""Offline regression suite. Arguments: multi-path checker, frozen one-path checker."""
from contextlib import redirect_stdout
import copy
import io
import gzip
import json
from pathlib import Path
import runpy
import sys
import tempfile
import unittest
from unittest.mock import patch
from urllib.error import HTTPError

new, old = map(Path, sys.argv[1:3])
api = runpy.run_path(str(new))
R, FILES, HEAD, BASE, BLOB, budget = (api[k] for k in ("Reader", "FILES", "HEAD", "BASE", "BLOB", "Budget"))
ARC = ["repository", "h0"]
raw_census = api["census"]


def fixture_census(*args, **kwargs):
    with redirect_stdout(io.StringIO()):
        return raw_census(*args, **kwargs)


api["census"] = fixture_census


def commit(h=HEAD, **es):
    return {"oid": h, **dict.fromkeys(FILES), **es}


def entry(alias):
    return {"oid": BLOB, "mode": 33188, "path": FILES[alias]}


def node(tip, n=17):
    return {"number": n, "baseRefName": "main", "baseRefOid": BASE, "headRefOid": HEAD,
            "state": "OPEN", "updatedAt": "2024-01-01T00:00:00Z", "mergedAt": None,
            "commits": {"nodes": [{"commit": tip}]}}


def page(*rows, more=False):
    return {"repository": {"pullRequests": {"nodes": list(rows),
            "pageInfo": {"hasNextPage": more, "endCursor": "a" if more else None}}}}


def err(alias, at=ARC, **opts):
    return {"type": "NOT_FOUND", "path": at + [alias],
            "message": f"Could not resolve file for path '{FILES[alias]}'.", **opts}


class Cases(unittest.TestCase):
    def setUp(self):
        self.b = budget(60)
        self.r = R(old, self.b)

    def norm(self, data, es, doc=None, var=None):
        payload = {"data": data, "errors": es}
        before = copy.deepcopy(payload)
        try:
            return self.r.normalize(payload, doc or self.r.fallback, {**FILES, "h0": HEAD} if var is None else var)
        finally:
            self.assertEqual(payload, before)

    def test_generated_queries_and_pinned_source(self):
        self.assertNotIn("commits", self.r.page)
        self.assertNotIn("file(path:", self.r.page)
        for count, q in [*self.r.batches.items(), (1, self.r.positive)]:
            for a in FILES:
                self.assertEqual(q.count("$" + a + ":String!"), 1)
                self.assertEqual(q.count(a + ":file(path:$" + a + "){oid path mode}"), count)
            self.assertNotIn("$path", q)
        with tempfile.TemporaryDirectory() as d:
            p = Path(d) / "different.py"
            p.write_bytes(old.read_bytes() + b"\n")
            with self.assertRaisesRegex(ValueError, "identity"):
                R(p, self.b)

    def test_both_reported_absent(self):
        d = {"repository": {"h0": commit()}}
        self.assertEqual(self.norm(d, [err(a) for a in FILES]), d)

    def test_absence_and_one_positive(self):
        c = commit(yangMills=entry("yangMills"))
        d = {"repository": {"h0": c}}
        self.assertEqual(self.norm(d, [err("hodge")]), d)
        self.assertEqual(api["entries"](c, HEAD, FILES)["yangMills"], entry("yangMills"))

    def test_mixed_fatal_errors_do_not_disappear(self):
        d = {"repository": {"h0": commit()}}
        for bad in (err("yangMills", type="FORBIDDEN"), err("yangMills", message=err("hodge")["message"]),
                    {"type": "RATE_LIMITED", "message": "wait"},
                    {**err("yangMills"), "path": ARC + ["notRequested"]},
                    {**err("hodge"), "path": ["repository", False, "hodge"]},
                    {**err("hodge"), "path": ["repository", "h2", "hodge"]}):
            with self.subTest(bad=bad):
                with self.assertRaises((ValueError, RuntimeError, IndexError)):
                    self.norm(d, [err("hodge"), bad])

    def test_absence_requires_explicit_null_bound_to_sha(self):
        for c in ({"oid": HEAD, "hodge": None}, commit("x" * 40), commit(yangMills=entry("yangMills"))):
            with self.subTest(c=c), self.assertRaises((ValueError, KeyError)):
                self.norm({"repository": {"h0": c}}, [err("yangMills")])
        with self.assertRaises(KeyError):
            api["entries"]({"oid": HEAD, "hodge": None}, HEAD, FILES)

    def test_wrong_variable_or_target_type_rejected(self):
        with self.assertRaises(ValueError):
            self.norm(page(), [], var={**FILES, "hodge": "reductions/wp-hodge-conjecture.R1.lean"})
        with self.assertRaises(ValueError):
            api["entries"](commit(hodge={**entry("hodge"), "path": "reductions/wp-hodge-conjecture.R1.lean"}),
                           HEAD, FILES)

    def test_fallback_exact_commit(self):
        d = {"repository": {"h0": commit()}}
        es = [err(a) for a in FILES]
        self.assertEqual(self.norm(d, es, self.r.fallback, {**FILES, "h0": HEAD}), d)
        with self.assertRaisesRegex(ValueError, "pinned commit"):
            self.norm(d, es, self.r.fallback, {**FILES, "h0": BASE})

    def test_original_graphql_error_survives_missing_data(self):
        for d, variables in ((self.r.page, {}), (self.r.fallback, {**FILES, "h0": HEAD})):
            with self.subTest(doc=d), self.assertRaisesRegex(RuntimeError, "field is unavailable"):
                self.r.normalize({"errors": [{"message": "field is unavailable"}]}, d, variables)

    def test_multi_head_negative_cannot_cross_aliases(self):
        d = {"repository": {"h0": commit(HEAD), "h1": commit(BASE, hodge=entry("hodge"))}}
        args = {**FILES, "h0": HEAD, "h1": BASE}
        es = [err("hodge"), err("yangMills", at=["repository", "h1"])]
        self.assertEqual(self.norm(d, es, self.r.batches[2], args), d)
        with self.assertRaises(ValueError):
            self.norm(d, es, self.r.batches[2], {**args, "h1": HEAD})

    def test_gateway_batch_bisection_preserves_order_and_all_paths(self):
        nodes = [node(None, 1), {**node(None, 2), "headRefOid": BASE}]
        failure = HTTPError("https://api.github.com/graphql", 502, "Bad Gateway", {}, None)
        with patch.object(self.r, "get", side_effect=[
                failure, {"repository": {"h0": commit(HEAD)}},
                {"repository": {"h0": commit(BASE, hodge=entry("hodge"))}}]) as get:
            result = list(self.r.with_heads(nodes))
            self.assertEqual([pr for pr, tip in result], nodes)
            self.assertEqual([tip["oid"] for pr, tip in result], [HEAD, BASE])
            self.assertIsNone(api["entries"](result[0][1], HEAD, FILES)["hodge"])
            self.assertEqual(api["entries"](result[1][1], BASE, FILES)["hodge"], entry("hodge"))
            self.assertEqual([call.args[0] for call in get.call_args_list],
                             [self.r.batches[2], self.r.batches[1], self.r.batches[1]])

    def test_gateway_singleton_and_non_gateway_failure_remain_fatal(self):
        nodes = [node(None, 1), {**node(None, 2), "headRefOid": BASE}]
        for group, code in ((nodes[:1], 502), (nodes, 403), (nodes, 429)):
            with self.subTest(code=code, count=len(group)), patch.object(self.r, "get", side_effect=
                    HTTPError("https://api.github.com/graphql", code, "failure", {}, None)) as get:
                with self.assertRaises(HTTPError):
                    list(self.r.with_heads(group))
                self.assertEqual(get.call_count, 1)

    def test_actual_immutable_batch_failure_preserves_completed_group(self):
        nodes = [{**node(None, i + 1), "headRefOid": f"{1000+i:040x}"} for i in range(21)]
        for pr in nodes:
            pr.pop("commits")
        first = {"repository": {f"h{i}": commit(p["headRefOid"]) for i, p in enumerate(nodes[:20])}}
        with tempfile.TemporaryDirectory() as d, patch.object(self.r, "controls", return_value={"ok": True}), \
                patch.object(self.r, "get", side_effect=[page(*nodes), first, RuntimeError("batch two failed")]):
            ans = api["census"](self.r, Path(d), self.b)
            self.assertFalse(ans["scan_complete"])
            self.assertEqual(ans["versions_with_all_paths"], 20)
            self.assertIn("batch two failed", ans["partial_error"]["message"])
            raw = gzip.decompress((Path(d) / "versions.jsonl.gz").read_bytes())
            self.assertEqual(ans["rows_sha256"], api["hashlib"].sha256(raw).hexdigest())
            self.assertEqual({json.loads(r)["head"] for r in raw.splitlines()}, {p["headRefOid"] for p in nodes[:20]})

    def controls(self, y=None, n=None):
        known = {"oid": BLOB, "mode": 33188, "path": self.r.one.PROOF}
        legacy = {"fork": {"object": {"oid": HEAD, "candidate": known}},
                  "upstream": {"object": {"oid": BASE, "candidate": None}}}
        positive = commit(**{a: known for a in FILES}) if y is None else y
        negative = commit(BASE) if n is None else n
        with patch.object(self.r.one, "query", return_value=legacy), patch.object(
                self.r, "get", side_effect=[{"repository": {"object": v}} for v in (positive, negative)]):
            return self.r.controls()

    def test_both_aliases_have_live_control_requirements(self):
        good = self.controls()
        for a in FILES:
            with self.subTest(alias=a):
                yes = {**good["all_positive_fork"], a: None}
                no = {**good["cash_paths_absent_at_pinned_parent"], a: entry(a)}
                with self.assertRaises(ValueError):
                    self.controls(y=yes)
                with self.assertRaises(ValueError):
                    self.controls(n=no)

    def replay(self, sequence, **kw):
        with tempfile.TemporaryDirectory() as d, patch.object(self.r, "controls", return_value={"ok": True}), \
                patch.object(self.r, "get", side_effect=sequence), patch.object(self.b, "sleep"), \
                patch.object(self.r, "with_heads", side_effect=lambda nodes:
                             ((p, p["commits"]["nodes"][0]["commit"]) for p in nodes)):
            ans = api["census"](self.r, Path(d), self.b, **kw)
            self.assertEqual(ans, json.loads((Path(d) / "report.json").read_text()))
            rows = gzip.decompress((Path(d) / "versions.jsonl.gz").read_bytes())
            self.assertEqual(ans["rows_sha256"], api["hashlib"].sha256(rows).hexdigest())
            self.assertEqual(ans["versions_with_all_paths"], len(rows.splitlines()))
            return ans

    def test_finished_and_real_hits(self):
        ans = self.replay([page(node(commit(hodge=entry("hodge")))), page(), page(), page()])
        self.assertTrue(ans["scan_complete"])
        self.assertEqual([h["kind"] for h in ans["hits"]], ["exact_proof_path"])
        self.assertEqual(ans["hits"][0]["path"], FILES["hodge"])

    def test_child_hit_is_bound_to_specific_path(self):
        child = "hodgeOrdinary"
        ans = self.replay([page(node(commit(**{child: entry(child)}))), page(), page(), page()])
        self.assertTrue(ans["scan_complete"])
        self.assertEqual([h["path"] for h in ans["hits"]], [FILES[child]])

    def test_unavailable_head_is_not_an_empty_tree(self):
        ans = self.replay([page(node(commit(BASE))), {"repository": {"object": None}}, page(), page(), page()])
        self.assertFalse(ans["scan_complete"])
        self.assertEqual((ans["versions_with_all_paths"], len(ans["unresolved_versions"])), (0, 1))

    def test_correct_fallback_is_counted(self):
        ans = self.replay([page(node(commit(BASE))), {"repository": {"object": commit()}}, page(), page(), page()])
        self.assertTrue(ans["scan_complete"])
        self.assertEqual(ans["versions_with_all_paths"], 1)

    def test_service_failure_preserves_checked_rows(self):
        ans = self.replay([page(node(commit())), RuntimeError("service down")])
        self.assertFalse(ans["scan_complete"])
        self.assertEqual(ans["versions_with_all_paths"], 1)
        self.assertIn("service down", ans["partial_error"]["message"])

    def test_changed_immutable_vector_is_not_accepted(self):
        ans = self.replay([page(node(commit()), node(commit(hodge=entry("hodge"))))])
        self.assertFalse(ans["scan_complete"])
        self.assertIn("immutable", ans["partial_error"]["message"])

    def test_transient_chronology_inversion_retries_same_page(self):
        older = {**node(commit(), 41), "state": "MERGED",
                 "updatedAt": "2099-01-01T00:00:00Z", "mergedAt": "2099-01-01T00:00:00Z"}
        newer = {**node(commit(hodge=entry("hodge")), 42), "state": "MERGED",
                 "headRefOid": BASE, "updatedAt": "2099-01-02T00:00:00Z",
                 "mergedAt": "2099-01-02T00:00:00Z"}
        newer["commits"] = {"nodes": [{"commit": commit(BASE, hodge=entry("hodge"))}]}
        answer = self.replay([page(), page(older, newer), page(newer, older), page(), page()])
        self.assertTrue(answer["scan_complete"])
        self.assertEqual(answer["phases"]["recent_merged"]["pages"], 1)
        self.assertEqual(answer["versions_with_all_paths"], 2)
        self.assertEqual([h["path"] for h in answer["hits"]], [FILES["hodge"]])

    def test_persistent_chronology_inversion_remains_incomplete(self):
        older = {**node(commit(), 41), "state": "MERGED",
                 "updatedAt": "2099-01-01T00:00:00Z", "mergedAt": "2099-01-01T00:00:00Z"}
        newer = {**older, "number": 42, "updatedAt": "2099-01-02T00:00:00Z"}
        answer = self.replay([page(), page(older, newer), page(older, newer), page(older, newer)])
        self.assertFalse(answer["scan_complete"])
        self.assertEqual(answer["versions_with_all_paths"], 0)
        self.assertEqual(answer["phases"]["recent_merged"]["pages"], 0)
        self.assertIn("chronological order", answer["partial_error"]["message"])

    def test_paging_limits_are_explicit(self):
        for seq, budget_n in (([page(more=True), page(more=True)], 5),
                              ([page(more=True)], 1)):
            with self.subTest(budget_n=budget_n):
                ans = self.replay(seq, max_pages=budget_n)
                self.assertFalse(ans["scan_complete"])
                self.assertIsNotNone(ans["partial_error"])


    def archive(self, directory, answer, *, legacy=False, change=None):
        root = Path(directory)
        report = copy.deepcopy(answer)
        files = {n: (root / n).read_bytes() for n in ("versions.jsonl.gz", "open-checkpoint.json")}
        producer = api["source_oid"](new)
        if legacy:
            report["schema"] = 2
            producer = api["LEGACY_FIVE"]
            files.pop("open-checkpoint.json")
        files["report.json"] = json.dumps(report).encode()
        files["source-blobs.txt"] = (producer + " " + api["SOURCE"] + "/cash_root_pr_paths.py\n" +
                                     api["SHARED"] + " " + api["SOURCE"] + "/pr_head_paths.py\n").encode()
        if change is not None:
            change(files)
        archive = root / "seed.zip"
        with api["zipfile"].ZipFile(archive, "w") as bundle:
            for name, data in files.items():
                bundle.writestr(name, data)
        sha = api["hashlib"].sha256(archive.read_bytes()).hexdigest()
        repo = {"full_name": "tharunekam/math-work"}
        run = {"id": 87, "head_sha": HEAD, "head_branch": "research/math-fleet/w390",
               "path": api["WORKFLOW"], "run_attempt": 2, "repository": repo, "head_repository": repo}
        meta = {"id": 42, "size_in_bytes": archive.stat().st_size, "expired": False,
                "digest": "sha256:" + sha, "workflow_run": {"id": 87, "head_sha": HEAD},
                "name": "w390-cash-root-pr-paths-" + HEAD + "-2"}
        return archive, meta, run, 42, sha

    def checked_partial(self, directory):
        nodes = [{**node(None, i), "headRefOid": f"{1000+i:040x}"} for i in range(1, 23)]
        def tips(group):
            return {"repository": {f"h{i}": commit(r["headRefOid"], **(
                {"hodge": entry("hodge")} if r["number"] == 1 else {})) for i, r in enumerate(group)}}
        sequence = [page(nodes[0], more=True), tips(nodes[:1]), page(*nodes[1:]), tips(nodes[1:21]),
                    OSError("502 native fixture")]
        with patch.object(self.r, "controls", return_value=self.controls()), \
                patch.object(self.r, "get", side_effect=sequence), patch.object(self.b, "sleep"):
            answer = api["census"](self.r, directory, self.b)
        self.assertIsNotNone(answer["partial_error"])
        self.assertEqual(answer["versions_with_all_paths"], 21)
        self.assertEqual(answer["phases"]["open"]["pages"], 1)
        return nodes, answer

    def test_resume_partial_page_reuses_heads_and_rechecks_moved_pr(self):
        with tempfile.TemporaryDirectory() as d, tempfile.TemporaryDirectory() as out:
            nodes, previous = self.checked_partial(d)
            seed = api["load_archive"](*self.archive(d, previous))
            queried, cursors = [], []
            moved = {**nodes[0], "headRefOid": "d" * 40}
            rebased = {**nodes[1], "baseRefOid": "c" * 40}
            metadata = iter([page(*nodes[1:]), page(moved, rebased), page(), page(), page(), page()])
            def get(doc, **v):
                if doc == self.r.page:
                    cursors.append(v["cursor"])
                    return next(metadata)
                queried.extend(v.values())
                return {"repository": {a: commit(h) for a, h in v.items()}}
            with patch.object(self.r, "controls", return_value=self.controls()), \
                    patch.object(self.r, "get", side_effect=get), patch.object(self.b, "sleep"):
                answer = api["census"](self.r, out, self.b, seed=seed)
            self.assertTrue(answer["scan_complete"])
            self.assertEqual(cursors, ["a", None, None, None, None, None])
            self.assertEqual(queried, [nodes[-1]["headRefOid"], moved["headRefOid"]])
            self.assertEqual(answer["versions_with_all_paths"], 24)
            self.assertEqual(len(answer["hits"]), 1)
            self.assertEqual(len(answer["historical_only_hits"]), 1)
            current = answer["open_metadata_this_pass"]
            self.assertTrue(current["complete_fresh_walk_and_updates"])
            self.assertEqual((current["distinct_prs"], current["resolved_prs"]), (2, 2))
            self.assertEqual(current["hits"], [])
            current_bytes = gzip.decompress((Path(out) / current["member"]).read_bytes())
            self.assertEqual(api["hashlib"].sha256(current_bytes).hexdigest(), current["uncompressed_sha256"])
            current_keys = {(r["number"], r["base"], r["head"]) for r in map(json.loads, current_bytes.splitlines())}
            self.assertIn((1, BASE, moved["headRefOid"]), current_keys)
            self.assertNotIn((1, BASE, nodes[0]["headRefOid"]), current_keys)
            self.assertNotIn((3, BASE, nodes[2]["headRefOid"]), current_keys)
            self.assertEqual((answer["started"], answer["recent_merged_since"]),
                             (previous["started"], previous["recent_merged_since"]))
            rows = [json.loads(l) for l in gzip.decompress((Path(out) / "versions.jsonl.gz").read_bytes()).splitlines()]
            self.assertIn((2, rebased["baseRefOid"], rebased["headRefOid"]),
                          {api["verified_row"](r) for r in rows})

    def test_legacy_five_paths_are_cache_only_and_two_paths_rejected(self):
        with tempfile.TemporaryDirectory() as d:
            _, answer = self.checked_partial(d)
            seed = api["load_archive"](*self.archive(d, answer, legacy=True))
            self.assertIsNone(seed["checkpoint"])
            self.assertEqual((len(seed["rows"]), len(seed["by_head"])), (0, 21))
            def two_paths(files):
                report = json.loads(files["report.json"])
                report["targets"] = {k: FILES[k] for k in ("hodge", "yangMills")}
                files["report.json"] = json.dumps(report).encode()
            with self.assertRaisesRegex(ValueError, "scope"):
                api["load_archive"](*self.archive(d, answer, legacy=True, change=two_paths))

    def test_restore_requires_authentic_artifact_attempt_and_digest(self):
        with tempfile.TemporaryDirectory() as d:
            _, answer = self.checked_partial(d)
            path, meta, run, aid, sha = self.archive(d, answer)
            for badmeta, badrun, digest in [(dict(meta, expired=True), run, sha),
                    (meta, dict(run, run_attempt=1), sha), (meta, dict(run, path="other"), sha),
                    (meta, dict(run, head_repository={"full_name": "elsewhere"}), sha),
                    (dict(meta, size_in_bytes=1), run, sha), (meta, run, "f"*64)]:
                with self.subTest(badmeta=badmeta, badrun=badrun, digest=digest), self.assertRaises(ValueError):
                    api["load_archive"](path, badmeta, badrun, aid, digest)

    def test_row_and_cursor_journal_checks_reject_tampering(self):
        with tempfile.TemporaryDirectory() as d:
            _, answer = self.checked_partial(d)
            def corrupt(files, which):
                report = json.loads(files["report.json"])
                if which == "missing field":
                    rows = [json.loads(x) for x in gzip.decompress(files["versions.jsonl.gz"]).splitlines()]
                    rows[0]["entries"].pop("hodgeOrdinary")
                    raw = b"".join(json.dumps(x).encode()+b"\n" for x in rows)
                    files["versions.jsonl.gz"] = gzip.compress(raw)
                    report["rows_sha256"] = api["hashlib"].sha256(raw).hexdigest()
                elif which in ("cursor", "boundary"):
                    checkpoint = json.loads(files["open-checkpoint.json"])
                    if which == "cursor":
                        checkpoint["pages"]["open"][0]["after"] = "untrusted"
                    else:
                        checkpoint["pages"]["open"][0]["last_version"][1] = "f"*40
                    raw = json.dumps(checkpoint).encode()
                    files["open-checkpoint.json"] = raw
                    report["checkpoint_sha256"] = api["hashlib"].sha256(raw).hexdigest()
                elif which == "rows":
                    report["rows_sha256"] = "0"*64
                elif which == "producer":
                    files["source-blobs.txt"] = files["source-blobs.txt"].replace(api["source_oid"](new).encode(), b"f"*40)
                else:
                    report["controls"]["all_positive_fork"]["hodge"] = None
                files["report.json"] = json.dumps(report).encode()
            for kind in ("missing field", "cursor", "boundary", "rows", "producer", "control"):
                with self.subTest(kind=kind), self.assertRaises(ValueError):
                    api["load_archive"](*self.archive(d, answer, change=lambda fs: corrupt(fs, kind)))

    def test_unresolved_historic_head_retried_after_leaving_roster(self):
        with tempfile.TemporaryDirectory() as d, tempfile.TemporaryDirectory() as out:
            known = self.controls()
            missing = {**node(None), "headRefOid": "a"*40}
            with patch.object(self.r, "controls", return_value=known), patch.object(self.b, "sleep"), \
                    patch.object(self.r, "get", side_effect=[page(missing), {"repository": {"h0": None}},
                                                              {"repository": {"object": None}}, page(), page(), page()]):
                earlier = api["census"](self.r, d, self.b)
            self.assertFalse(earlier["scan_complete"])
            seed = api["load_archive"](*self.archive(d, earlier))
            self.assertEqual(len(seed["gaps"]), 1)
            seq = [page(), page(), page(), page(), page(),
                   {"repository": {"object": commit(missing["headRefOid"], hodge=entry("hodge"))}}]
            with patch.object(self.r, "controls", return_value=known), patch.object(self.b, "sleep"), \
                    patch.object(self.r, "get", side_effect=seq):
                later = api["census"](self.r, out, self.b, seed=seed)
            self.assertTrue(later["scan_complete"])
            self.assertEqual(len(later["hits"]), 1)
            self.assertEqual(later["hits_observed_this_pass"], [])


unittest.main(argv=[sys.argv[0]], verbosity=2)
