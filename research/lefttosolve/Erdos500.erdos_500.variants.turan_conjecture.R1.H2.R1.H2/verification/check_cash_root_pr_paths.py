"""Offline regression suite. Arguments: multi-path checker, frozen one-path checker."""
import copy
import gzip
import json
from pathlib import Path
import runpy
import sys
import tempfile
import unittest
from unittest.mock import patch

new, old = map(Path, sys.argv[1:3])
api = runpy.run_path(str(new))
R, FILES, HEAD, BASE, BLOB, budget = (api[k] for k in ("Reader", "FILES", "HEAD", "BASE", "BLOB", "Budget"))
ARC = ["repository", "h0"]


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

    def test_paging_limits_are_explicit(self):
        for seq, budget_n in (([page(more=True), page(more=True)], 5),
                              ([page(more=True)], 1)):
            with self.subTest(budget_n=budget_n):
                ans = self.replay(seq, max_pages=budget_n)
                self.assertFalse(ans["scan_complete"])
                self.assertIsNotNone(ans["partial_error"])


unittest.main(argv=[sys.argv[0]], verbosity=2)
