"""Offline tests for the claim-time reader; all network responses are fixtures."""
import importlib.util
import http.client
import io
import json
import sqlite3
import time
import tempfile
from types import SimpleNamespace
from unittest.mock import Mock
from pathlib import Path
import unittest
from unittest.mock import patch

spec = importlib.util.spec_from_file_location("claim_tail", Path(__file__).with_name("claim_tail.py"))
ct = importlib.util.module_from_spec(spec)
spec.loader.exec_module(ct)
A, B, C, D = (c * 40 for c in "abcd")
TARGET = "proofs/mo-261700.lean"
DIRECT = "reductions/mo-450397.R163.lean"


def pr(n=1, head=A, state="OPEN", count=1):
    return {"id":"node"+str(n), "number":n, "state":state, "baseRefName":"main",
            "headRefOid":head,"baseRefOid":B,"updatedAt":"2026-12-05T03:00:00Z",
            "changedFiles":count,"mergedAt":"2026-12-05T02:55:00Z" if state=="MERGED" else None,
            "mergeCommit":{"oid":C} if state=="MERGED" else None}


class Api:
    def __init__(self):
        self.used=0
        self.graph=[]
        self.rest=[]

    def graphql(self, query, **kwargs):
        self.used+=1
        value=self.graph.pop(0)
        if isinstance(value,Exception):
            raise value
        return value

    def request(self, path):
        self.used+=1
        value=self.rest.pop(0)
        if isinstance(value,Exception):
            raise value
        return value


def changed(r, *files, more=False):
    return {**r,"files":{"nodes":[{"path":f[0],"changeType":f[1]} for f in files],
                         "pageInfo":{"hasNextPage":more}}}


def page(rows, more=False, cursor=None):
    return {"repository":{"pullRequests":{"nodes":rows,"pageInfo":{"hasNextPage":more,"endCursor":cursor}}}}


class TailTest(unittest.TestCase):
    def test_incomplete_http_body_retries_with_budget(self):
        def truncated():
            res=io.BytesIO(b"")
            res.read=Mock(side_effect=http.client.IncompleteRead(b"part",10085008))
            res.headers={}
            return res
        result=io.BytesIO(b'{"safe":true}');result.headers={}
        api=ct.GitHub(None,4,60,0)
        with patch.object(ct,"urlopen",side_effect=[truncated(),result]),patch.object(ct.time,"sleep"):
            self.assertEqual(api.request("fork-tree"),{"safe":True})
        self.assertEqual(api.used,2)
        with patch.object(ct,"urlopen",side_effect=[truncated() for _ in range(4)]),patch.object(ct.time,"sleep"):
            api=ct.GitHub(None,4,60,0)
            with self.assertRaisesRegex(ct.Incomplete,"IncompleteRead"):
                api.request("fork-tree")
            self.assertEqual(api.used,4)

    def test_repeated_truncation_writes_partial_receipt(self):
        def fail(api,*args):
            def truncated(*unused,**kw):
                response=io.BytesIO(b"");response.headers={}
                response.read=Mock(side_effect=http.client.IncompleteRead(b"data",10085008))
                return response
            with patch.object(ct,"urlopen",side_effect=truncated),patch.object(ct.time,"sleep"):
                api.request("fork-tree")
        with tempfile.TemporaryDirectory() as temp:
            dest=Path(temp)/"tail.json"
            argv=["claim_tail","--native-zip","native.zip","--initial-summary","s.json",
                  "--summary-sha256","ab","--output",str(dest)]
            with patch.object(ct.sys,"argv",argv),patch.object(ct,"native_input",return_value=({},set(),{})), \
                 patch.object(ct,"run",side_effect=fail):
                self.assertEqual(ct.main(),2)
            report=json.loads(dest.read_text())
            self.assertFalse(report["tail_complete"])
            self.assertFalse(report["claim_clearance"])
            self.assertEqual(report["requests"],4)
            self.assertIn("IncompleteRead",report["error"])

    def test_verified_directory_avoids_large_rest_response(self):
        db=sqlite3.connect(":memory:")
        db.execute("CREATE TABLE trees(kind TEXT,oid TEXT,data TEXT,PRIMARY KEY(kind,oid))")
        dirs={"proofs":C,"reductions":None,"statements":None}
        db.execute("INSERT INTO trees VALUES (?,?,?)",("root",B,json.dumps(dirs)))
        fetch=Mock(return_value=({C:{}},None))
        api=SimpleNamespace(reserve=Mock(),deadline=time.monotonic()+60,
                            request=Mock(return_value={"sha":A,"tree":{"sha":B}}))
        api.certified=ct.CertifiedTrees(api,db,None,fetch,None)
        self.assertEqual(ct.tree_targets(api,ct.FORK,A,{}),{})
        self.assertEqual(ct.tree_targets(api,ct.FORK,A,{}),{})
        self.assertEqual([c.args[0] for c in api.request.call_args_list],
                         [f"repos/{ct.FORK}/git/commits/{A}"]*2)
        self.assertEqual(fetch.call_count,1)
        self.assertEqual((api.certified.fetched,api.certified.hits),(1,3))
        db.close()

    def test_target_scope(self):
        for p in (TARGET,DIRECT,"statements/wp-birch-and-swinnerton-dyer-conjecture.lean"):
            self.assertTrue(ct.relevant(p))
        for p in ("proofs/mo-261700.R1.H1.lean","reductions/mo-450397.R01.lean",
                  "reductions/Erdos687.erdos_687.parts.iii.R2.lean"):
            self.assertFalse(ct.relevant(p))

    def test_inclusive_page_and_bad_duplicate(self):
        api=Api()
        a=pr()
        a["updatedAt"]=ct.SINCE
        b={**pr(2),"updatedAt":"2026-12-05T02:38:45Z"}
        api.graph=[page([a],True,"second"),page([b])]
        output={}
        ct.recent(api,ct.UPSTREAM,ct.date(ct.SINCE),output)
        self.assertEqual(list(output),[(ct.UPSTREAM,1)])
        api.graph=[page([a],True,"second"),page([a])]
        with self.assertRaises(ct.Incomplete):
            ct.recent(api,ct.UPSTREAM,ct.date(ct.SINCE),{})

    def test_malformed_pr_is_recorded_and_next_pr_survives(self):
        api=Api()
        api.graph=[page([{**pr(),"headRefOid":None},pr(2)])]
        output,errors={},[]
        ct.recent(api,ct.UPSTREAM,ct.date(ct.SINCE),output,errors)
        self.assertEqual(list(output),[(ct.UPSTREAM,2)])
        self.assertEqual(errors[0]["number"],1)

    def test_paginated_rename_and_head_change(self):
        r=pr(count=101)
        rows=[{"filename":"unrelated/"+str(i),"status":"added"} for i in range(100)]
        last=[{"filename":"archive/old.lean","previous_filename":TARGET,"status":"renamed"}]
        for stale in (False,True):
            with self.subTest(stale=stale):
                api=Api()
                api.graph=[{"nodes":[changed(r,more=True)]},{"nodes":[{**r,"headRefOid":D if stale else A}]}]
                api.rest=[rows,last]
                key=(ct.UPSTREAM,1)
                results={}
                ct.check_files(api,[(key,r)],results)
                answer=results[(key,ct.revision(r))]
                if stale:
                    self.assertIn("unresolved",answer)
                else:
                    self.assertEqual(answer["matches"][0]["previous"],TARGET)
                    self.assertEqual(answer["changed_files"],101)

    def test_file_count_and_missing_rows(self):
        for n,files,more in [(2,[(TARGET,"ADDED")],False),(3001,[],True),
                             (2,[(TARGET,"ADDED"),(TARGET,"ADDED")],False)]:
            api=Api()
            r=pr(count=n)
            api.graph=[{"nodes":[changed(r,*files,more=more)]}]
            key=(ct.FORK,1)
            results={}
            ct.check_files(api,[(key,r)],results)
            self.assertIn("unresolved",results[(key,ct.revision(r))])

    def test_pinned_tree_rejects_truncation(self):
        api=Api()
        api.rest=[{"sha":A,"tree":{"sha":B}},
                  {"sha":B,"truncated":False,"tree":[{"type":"tree","path":"reductions","sha":C}]},
                  {"sha":C,"truncated":False,"tree":[{"type":"blob","mode":"100644",
                       "path":DIRECT.split("/")[1],"sha":D}]}]
        self.assertEqual(ct.tree_targets(api,ct.FORK,A,{}),{DIRECT:{"mode":"100644","object":D}})
        api.rest=[{"sha":A,"tree":{"sha":B}},{"sha":B,"truncated":True,"tree":[]}]
        with self.assertRaises(ct.Incomplete):
            ct.tree_targets(api,ct.FORK,A,{})

    def test_full_delta_handles_native_retarget_tombstone_and_fork(self):
        r=pr()
        closed=pr(2,state="CLOSED")
        merged=pr(3,state="MERGED")
        snap=({(ct.UPSTREAM,1):r,(ct.UPSTREAM,2):closed,(ct.FORK,3):merged},
              {"main":B,"new":C},A,[])
        api=Api()
        api.graph=[{"nodes":[changed(r,(DIRECT,"ADDED")),changed(merged,(TARGET,"ADDED"))]}]
        with patch.object(ct,"snapshot",side_effect=[snap,snap]),patch.object(ct,"tree_targets",
                side_effect=lambda api,repo,head,cache: {TARGET:{"object":D,"mode":"100644"}}
                            if repo==ct.FORK else {}):
            z=ct.run(api,{"native_merge_cutoff":"2026-12-03T00:00:00Z","canonical_entries":{}},
                     {(ct.UPSTREAM,1,"OPEN",A)},{"main":B,"removed":D},2)
        self.assertTrue(z["tail_complete"])
        rr={(r["repo"],r["number"]):r for r in z["pull_requests"]}
        self.assertTrue(rr[(ct.UPSTREAM,1)]["same_native_version"])
        self.assertEqual(rr[(ct.UPSTREAM,1)]["matches"][0]["path"],DIRECT)
        self.assertEqual(rr[(ct.UPSTREAM,2)]["method"],"closed_unmerged")
        self.assertEqual(rr[(ct.FORK,3)]["version"],C)
        self.assertEqual(z["removed_fork_refs"],["removed"])
        self.assertIn(TARGET,z["fork_deltas"]["new"]["differences_from_current_main"])
        self.assertFalse(z["claim_clearance"])

    def test_canonical_target_change_rechecks_unchanged_fork_heads(self):
        snapshot=({},{"main":B,"alias":B},A,[])
        initial={"native_merge_cutoff":"2026-12-03T00:00:00Z",
                 "canonical_entries":{TARGET:{"object":D,"mode":"100644"}}}
        calls=[]
        def lookup(api, repo, sha, cache):
            calls.append((repo,sha))
            return initial["canonical_entries"] if repo==ct.FORK else {}
        with patch.object(ct,"snapshot",side_effect=[snapshot,snapshot]),patch.object(ct,"tree_targets",
                side_effect=lookup):
            z=ct.run(Api(),initial,set(),{"main":B,"alias":B},1)
        self.assertEqual(calls,[(ct.UPSTREAM,A),(ct.FORK,B)])
        self.assertTrue(z["canonical_target_entries_changed"])
        self.assertTrue(z["tail_complete"])
        self.assertIn(TARGET,z["fork_deltas"]["alias"]["differences_from_current_main"])

    def test_final_drift_is_explicit(self):
        first=({},{"main":B},A,[])
        last=({(ct.UPSTREAM,1):pr()},{"main":B,"new":D},A,[])
        with patch.object(ct,"snapshot",side_effect=[first,last]),patch.object(ct,"tree_targets",return_value={}):
            z=ct.run(Api(),{"native_merge_cutoff":"2026-12-03T00:00:00Z","canonical_entries":{}},set(),{"main":B},1)
        self.assertFalse(z["tail_complete"])
        self.assertIn("unresolved",z["pull_requests"][0])
        self.assertIn("unresolved",z["fork_deltas"]["new"])

    def test_enumeration_failure_retains_read_rows(self):
        api=Api()
        api.graph=[page([pr()],True,"next-page"),ct.Incomplete("request budget"),page([])]
        api.rest=[[{"name":"main","commit":{"sha":D}}],{"ref":"refs/heads/main","object":{"type":"commit","sha":A}}]
        prs,refs,main,issues=ct.snapshot(api)
        self.assertEqual(list(prs),[(ct.UPSTREAM,1)])
        self.assertEqual(refs,{"main":D})
        self.assertEqual(main,A)
        self.assertIn("request budget",issues[0]["unresolved"])


if __name__=="__main__":
    unittest.main()
