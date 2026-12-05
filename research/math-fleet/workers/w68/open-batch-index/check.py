"""Exercise terminal observations, durable version reuse and ambiguous path names offline."""
import gzip
import importlib.util
import json
from pathlib import Path
import tempfile
from unittest import TestCase, main, mock

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("batch_index", HERE / "audit.py")
audit = importlib.util.module_from_spec(spec)
spec.loader.exec_module(audit)


def pr(number, base="b", head="a"):
    return {"id": f"PR_{number}", "number": number, "title": "[batch] case",
            "state": "OPEN", "author": {"login": "writer"}, "repository": {"nameWithOwner": audit.oma.UPSTREAM},
            "baseRefName": "main", "baseRefOid": base * 40, "headRefOid": head * 40,
            "createdAt": "2026-12-05T01:00:00Z", "updatedAt": "2026-12-05T02:00:00Z"}


def node(p, paths):
    return {**p, "changedFiles": len(paths), "files": {"totalCount": len(paths),
            "pageInfo": {"hasNextPage": False}, "nodes": [{"path": s, "changeType": "ADDED"} for s in paths]}}


class TestBatchIndex(TestCase):
    def test_partial_then_terminal_preserves_versions_and_rejects_changed_base(self):
        a, b, c = pr(1), pr(2), pr(3)
        changed = pr(1, base="c")
        config = json.loads((HERE / "watch.json").read_text())
        target = config["exact_paths"][0]
        outside = "other/name\tand\nnewline"
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp)
            cache = audit.Cache(out / "cache.sqlite")
            budget = mock.Mock()
            budget.quota = {}
            stale = node(pr(2, head="f"), [target])
            with mock.patch.object(audit, "light_group", return_value=({
                    "p0": node(a, [outside, target]), "p1": stale, "p2": node(c, [])}, {})), \
                 mock.patch.object(audit,"projected_files",side_effect=ValueError("revision changed")):
                errors = audit.hydrate({1:a, 2:b, 3:c}, cache, budget)
            self.assertIn(2, errors)
            self.assertIsNotNone(cache.get(a))
            self.assertIsNone(cache.get(b))
            self.assertIsNotNone(cache.get(c))
            self.assertIsNone(cache.get(changed))
            cache.db.close()
            cache = audit.Cache(out / "cache.sqlite")
            with mock.patch.object(audit, "light_group", return_value=({"p0":node(changed, ["other"])},{})) as fetch:
                audit.hydrate({1:changed, 3:c}, cache, budget)
                self.assertEqual([x["number"] for x in fetch.call_args.args[0]], [1])
            initial = ("initial", {1:a,2:b,3:c}, {"complete": True})
            terminal = ("terminal", {1:changed,3:c}, {"complete": True})
            audit.emit(out, cache, [initial,terminal], errors, budget, None)
            report = json.loads((out / "summary.json").read_text())
            self.assertEqual((report["status"],report["verified"]),("COMPLETE_FOR_LISTED_VERSIONS",2))
            self.assertFalse(report["claim_clearance"])
            self.assertEqual(report["watched_path_observations"][target], 0)
            with gzip.open(out / "initial-watched.jsonl.gz","rt") as stream:
                self.assertEqual([json.loads(line)["pr"] for line in stream],[1])
            with gzip.open(out / "verified-versions.jsonl.gz","rt") as stream:
                history = [json.loads(line) for line in stream]
            self.assertEqual(len(history),3)
            self.assertIn(outside,history[0]["paths"])
            audit.emit(out, cache, [initial,("terminal",{1:changed},{"complete":False})], {}, budget, "provider")
            self.assertEqual(json.loads((out/"summary.json").read_text())["status"],"PARTIAL")
            cache.db.close()

    def test_incomplete_intervals_preserve_positive_rows(self):
        rows = [pr(1),pr(2)]
        def fake(updated_since, observe, created_window):
            if created_window[0] == 0:
                observe(rows[0])
                raise audit.oma.Unavailable("incomplete inventory")
            if len(seen) == 0:
                seen.append(True)
                observe(rows[1])
                return {2:rows[1]}
            return {}
        seen = []
        with mock.patch.object(audit.oma,"open_competing_batches",side_effect=fake):
            result, meta = audit.inventory(mock.Mock())
        self.assertEqual(sorted(result),[1,2])
        self.assertFalse(meta["complete"])
        self.assertEqual(len(meta["windows"]),15)

    def test_partial_graphql_falls_back_to_rest_and_binds_the_revision(self):
        a,b=pr(1),pr(2)
        removed="proofs/root.lean"
        renamed="elsewhere/new\tname"
        payload=[{"filename":renamed,"status":"renamed","previous_filename":removed}]
        with tempfile.TemporaryDirectory() as tmp:
            cache=audit.Cache(Path(tmp)/"db")
            with mock.patch.object(audit,"light_group",side_effect=[({"p0":node(a,["ok"])},{"p1":"timed out"}),
                    ({"p0":b},{})]),mock.patch.object(audit,"api_json",return_value=payload):
                errors=audit.hydrate({1:a,2:b},cache,mock.Mock())
            self.assertFalse(errors)
            count, paths, _=cache.get(b)
            self.assertEqual((count,set(json.loads(paths))),(1,{removed,renamed}))
            cache.db.close()

    def test_file_query_skips_expensive_count_and_rejects_duplicates(self):
        a=pr(1)
        with mock.patch.object(audit,"api_json",return_value={"data":{"p0":a}}) as call:
            audit.light_group([a])
        query=call.call_args.args[1]["query"]
        self.assertNotIn("changedFiles",query)
        self.assertNotIn("totalCount",query)
        self.assertIn("files(first:20)",query)
        with self.assertRaises(ValueError):
            audit.small_files(a,node(a,["same","same"]))

    def test_native_linear_history_verifies_every_changed_path(self):
        with tempfile.TemporaryDirectory() as folder:
            repo=Path(folder)
            audit.git(repo,["init","-q","--bare"])
            one=audit.git(repo,["hash-object","-w","--stdin"],data=b"one").decode().strip()
            def tree(name):
                return audit.git(repo,["mktree"],data=f"100644 blob {one}\t{name}\n".encode()).decode().strip()
            def commit(tree_id,parents=()):
                command=["-c","user.name=Fixture","-c","user.email=fixture@example.org","commit-tree",tree_id]
                for parent in parents: command.extend(["-p",parent])
                return audit.git(repo,command,data=b"fixture\n").decode().strip()
            base=commit(tree("old"))
            head=commit(tree("new"),[base])
            current={**pr(1),"headRefOid":head}
            self.assertEqual(audit.linear_paths(repo,current,1),(base,{"old","new"},None))
            other=commit(tree("third"),[base])
            merge=commit(tree("merged"),[head,other])
            self.assertIsNone(audit.linear_paths(repo,{**current,"headRefOid":merge},1))
            main_tip=commit(tree("main"),[base])
            divergent={**current,"baseRefOid":main_tip,"headRefOid":merge}
            self.assertEqual(audit.full_merge_pair(repo, main_tip, merge), (base, 3))
            self.assertEqual(audit.certified_merge_base(repo,divergent,3),base)
            self.assertIsNone(audit.certified_merge_base(repo,divergent,2))
            self.assertEqual(audit.certified_merge_base(repo,divergent,None),base)
            # A shallow merge can expose a candidate while hiding an outgoing
            # parent. The complete-edges test must reject that truncated graph.
            shallow=repo/"shallow"
            shallow.write_text(other+"\n")
            with self.assertRaisesRegex(ValueError, "shallow"):
                audit.full_merge_pair(repo, main_tip, merge)
            self.assertEqual(audit.certified_merge_base(repo,divergent,None),base)
            visible=commit(tree("visible"),[base])
            hidden=commit(tree("hidden"),[other])
            side=commit(tree("side"),[hidden])
            unknown=commit(tree("unknown"),[visible,side])
            shallow.write_text(side+"\n")
            self.assertIsNone(audit.certified_merge_base(repo,{**divergent,"headRefOid":unknown},None))

    def test_projected_pagination_uses_supported_cli_options(self):
        items=[{"filename":f"file-{n}","status":"added","previous_filename":None} for n in range(100)]
        with mock.patch.object(audit,"api_json",side_effect=[items,[{"filename":"other","status":"renamed",
                "previous_filename":"prior"}]]) as call:
            size,paths=audit.projected_files(pr(1))
        self.assertEqual(size,101)
        self.assertIn("prior",paths)
        self.assertEqual(call.call_count,2)
        self.assertNotIn("--slurp",call.call_args.args[0])
        self.assertTrue(call.call_args.args[0][-1].endswith("&page=2"))

    def test_exact_watched_roots(self):
        match = audit.watch_function({"exact_paths":["proofs/leaf.lean"],"target_roots":["a.b"]})
        self.assertEqual(match("reductions/a.b.R104.lean"),["a.b"])
        self.assertEqual(match("reductions/a.b.R01.lean"),["a.b"])
        self.assertEqual(match("reductions/a.b.R00.lean"),[])
        self.assertEqual(match("reductions/a.b.R104.H1.R1.lean"),[])
        self.assertEqual(match("statements/a.b.lean"),["a.b"])
        self.assertEqual(match("proofs/leaf.lean"),["proofs/leaf.lean"])


if __name__ == "__main__":
    main()
