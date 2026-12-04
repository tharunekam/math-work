"""Real immutable registry bytes, simulated read transport and atomic remote ref."""
import base64
import datetime as dt
import gzip
import hashlib
import json
from pathlib import Path
import sys
import os
import subprocess
import tempfile
from unittest.mock import patch
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
import relay as r

HEAD = "c3d92d3e54b265de6fceb5c44e62a20618e2ad74"
OLD = "7e4e89f7cb09e163b7629c3468335ead0e5eba16"
OLD_BLOB = "ec90cc6dbac48d9b32fa4b34cc542302de8af836"
OPS_BLOB = "183a2626024701e1a0d9e0d1edaef017d3f948c5"
N = dt.datetime.fromisoformat("2026-12-04T11:40:42+00:00")
WHEN = r.timestamp(N)
CHECKPOINT = {"commit": "90fbdca3f1aa5dd94fda4fe4cbe04c9a4f885459",
              "path":"research/math-fleet/workers/w19/runs/20261204T0609Z-erdos592/CONTINUATION.md"}
OWNER = "w19-20261204-1140"
CLAIM = {"op": "claim", "run_id": OWNER}
FIX = ROOT / "tests/fixtures"
def data(name):
    return gzip.decompress((FIX / (name + ".gz")).read_bytes())


class Sim:
    def __init__(self):
        self.refs = {r.OPS: HEAD, r.LEGACY: OLD, "main": r.PLANNER_HEAD, r.WORKER: CHECKPOINT["commit"]}
        self.trees = {HEAD: {r.CONTROL: data("operations.json")}, OLD: {r.OLD_CONTROL: data("legacy.json")},
                      r.PLANNER_HEAD: {r.PLANNER_PATH: data("agent_claims.py")},
                      CHECKPOINT["commit"]: {CHECKPOINT["path"]: b"durable historical checkpoint"}}
        self.commits = {}
        self.writes = []
        self.hook = None
        self.after = None
        self.i = 0
        self.head_hook = None

    def head(self, branch):
        if self.head_hook:
            self.head_hook(self, branch)
        return self.refs[branch]

    def file(self, oid, path, limit=r.MAX_BLOB):
        if path not in self.trees.get(oid, {}):
            raise r.Refusal("file absent")
        raw = self.trees[oid][path]
        return r.git_blob(raw), raw

    def commit(self, oid):
        return self.commits[oid]

    def new(self, ref, changes, message):
        parent = self.refs.get(ref)
        self.i += 1
        key = hashlib.sha1(f"{self.i}:{parent}:{message}".encode()).hexdigest()
        tree = self.trees.get(parent, {}).copy()
        tree.update(changes)
        self.trees[key] = tree
        self.commits[key] = {"sha":key,"parents":[{"sha":parent}] if parent else [],
                             "committer":{"date":WHEN},"message":message}
        self.refs[ref] = key
        return key

    def reachable(self, a, b):
        while b != a:
            parent = self.commits.get(b, {}).get("parents")
            if not parent:
                return False
            b = parent[0]["sha"]
        return True

    def prior(self, b, marker, since):
        while b in self.commits:
            c = self.commits[b]
            if c["message"].splitlines()[-1:] == [marker]:
                return b
            b = c["parents"][0]["sha"] if c["parents"] else None
        return None

    def append(self, parent, content, op, message):
        if self.hook:
            hook, self.hook = self.hook, None
            hook(self)
        if self.refs[r.OPS] != parent:
            raise r.TransportError("stale expected parent")
        commit = self.new(r.OPS, {r.CONTROL:content}, f"w19: {op} Erdős 592 lease\n\n" + message)
        self.writes.append((parent, commit, r.OPS, r.CONTROL))
        if self.after:
            self.after(self)
        return commit

    def put(self, q):
        return self.new(r.INBOX, {r.REQUEST:json.dumps(q).encode()}, "inbox request")

    def run(self, q, sha=None, **kwargs):
        record = {"attempts":[]}
        sha = sha or self.put(q)
        status = r.handle(self, sha, r.request(json.dumps(q).encode()), record,
                          now=kwargs.pop("now",lambda:N), **kwargs)
        return status, record


class Tests(unittest.TestCase):
    def setUp(self):
        self.s = Sim()

    def test_real_bytes(self):
        self.assertEqual(r.git_blob(data("operations.json")), OPS_BLOB)
        self.assertEqual(r.git_blob(data("legacy.json")), OLD_BLOB)
        self.assertEqual(r.git_blob(data("agent_claims.py")), r.PLANNER_BLOB)
        self.assertEqual(hashlib.sha256(data("agent_claims.py")).hexdigest(), r.PLANNER_SHA256)

    def test_read_only_and_full_decision(self):
        status, rec = self.s.run(dict(CLAIM, op="diagnostic"))
        self.assertEqual(status, "diagnostic")
        row = rec["attempts"][0]
        self.assertEqual((row["operations_head"],row["operations_blob"],row["legacy_head"],row["legacy_blob"]),
                         (HEAD, OPS_BLOB, OLD, OLD_BLOB))
        self.assertEqual(row["planner_decision"]["status"], "claim")
        self.assertEqual(row["planner_decision"]["generation"], 5)
        self.assertIn("content", row["planner_decision"])
        self.assertEqual(self.s.writes, [])

    def test_lifecycle_and_generation(self):
        status, rec = self.s.run(CLAIM)
        self.assertEqual(status, "applied")
        self.assertEqual(self.s.run(CLAIM)[0],"already_owned")
        check = dict(CLAIM,op="heartbeat",generation=5,checkpoint=CHECKPOINT)
        self.assertEqual(self.s.run(dict(check,generation=4))[0],"planner_refused")
        self.assertEqual(self.s.run(dict(check,run_id="w19-other"))[0],"planner_refused")
        self.assertEqual(self.s.run(dict(CLAIM,run_id="w19-other"))[0],"planner_declined")
        self.assertEqual(self.s.run(check)[0],"applied")
        self.assertEqual(self.s.run(dict(check,op="release"))[0],"applied")
        self.assertEqual(len(self.s.writes),3)
        current=json.loads(self.s.trees[self.s.refs[r.OPS]][r.CONTROL])
        original=json.loads(data("operations.json"))
        rec=current["tasks"][r.KEY]
        self.assertEqual((rec["run_id"],rec["generation"],rec["expires_at"],rec["checkpoint"]),
                         (OWNER,5,None,CHECKPOINT))
        self.assertEqual(original["revision"]+3,current["revision"])
        del original["tasks"][r.KEY],current["tasks"][r.KEY]
        self.assertEqual(original["tasks"], current["tasks"])
        self.assertTrue(all(z[2:]==(r.OPS,r.CONTROL) for z in self.s.writes))

    def test_race_preserves_other_task(self):
        def race(s):
            state=json.loads(s.trees[s.head(r.OPS)][r.CONTROL])
            state["revision"]+=1
            state["tasks"]["cleanup:test-race"]={**state["tasks"][r.KEY],"run_id":"another-worker"}
            s.new(r.OPS,{r.CONTROL:json.dumps(state).encode()},"concurrent unrelated task")
        self.s.hook=race
        status, rec=self.s.run(CLAIM)
        self.assertEqual(status,"applied")
        self.assertEqual(len(rec["attempts"]),2)
        self.assertIn("cleanup:test-race",json.loads(rec["attempts"][-1]["planner_decision"]["content"])["tasks"])

    def test_race_defers_new_owner(self):
        def race(s):
            src=json.loads(s.trees[s.head(r.OPS)][r.CONTROL])
            src["revision"]+=1
            src["tasks"][r.KEY].update(run_id="another-owner",generation=5,expires_at="2026-12-04T13:10:00Z")
            s.new(r.OPS,{r.CONTROL:json.dumps(src).encode()},"another legitimate winner")
        self.s.hook=race
        status,rec=self.s.run(CLAIM)
        self.assertEqual((status,rec["attempts"][-1]["planner_decision"]["status"]),("planner_declined","busy"))
        self.assertFalse(self.s.writes)

    def test_moved_legacy_replans_before_write(self):
        reads=[]
        def change(s,ref):
            if ref==r.LEGACY:
                reads.append(ref)
                if len(reads)==2:
                    s.head_hook=None
                    src=json.loads(data("legacy.json"))
                    src["targets"][r.TASK]={"lease":{"expires_at":"2026-12-04T13:00:00Z"}}
                    s.new(r.LEGACY,{r.OLD_CONTROL:json.dumps(src).encode()},"new legacy lease")
        self.s.head_hook=change
        status,rec=self.s.run(CLAIM)
        self.assertEqual((status,rec["attempts"][-1]["planner_decision"]["status"]),("planner_declined","legacy_owned"))
        self.assertFalse(self.s.writes)

    def test_timeout_after_success_and_rerun(self):
        def lost(s):
            s.after=None
            raise r.TransportError("response lost")
        self.s.after=lost
        sha=self.s.put(CLAIM)
        status,rec=self.s.run(CLAIM,sha)
        self.assertEqual(status,"applied_reconciled")
        hist=rec["attempts"][0]["replayed_decision"]
        self.assertEqual(hist["operations_head"],HEAD)
        self.assertEqual(hist["planner_decision"],rec["attempts"][0]["planner_decision"])
        self.assertEqual(self.s.run(CLAIM,sha,attempt_no=2)[0],"already_applied")
        self.assertEqual(len(self.s.writes),1)

    def test_unconfirmed_write_and_fresh_rerun_fail_closed(self):
        def deny(s):
            raise r.TransportError("unconfirmed")
        self.s.hook=deny
        sha=self.s.put(CLAIM)
        with self.assertRaisesRegex(r.Refusal,"unconfirmed"):
            self.s.run(CLAIM,sha)
        with self.assertRaisesRegex(r.Refusal,"rerun"):
            self.s.run(CLAIM,sha,attempt_no=2)
        self.assertFalse(self.s.writes)

    def test_old_or_superseded_requests(self):
        sha=self.s.put(CLAIM)
        with self.assertRaisesRegex(r.Refusal,"stale"):
            self.s.run(CLAIM,sha,now=lambda:N+dt.timedelta(hours=1))
        self.s.put(dict(CLAIM,run_id="w19-new"))
        with self.assertRaisesRegex(r.Refusal,"superseded"):
            self.s.run(CLAIM,sha)
        self.assertFalse(self.s.writes)

    def test_invalid_schema(self):
        for raw in [b'{"op":"claim","op":"release","run_id":"w19-ok"}', b"["*1200, b"{}"*1100]:
            with self.assertRaises(r.Refusal):r.request(raw)
        bad=[dict(CLAIM,op="complete"),dict(CLAIM,run_id="w20-other"),dict(CLAIM,task="other"),
             dict(CLAIM,generation=1),dict(CLAIM,op="release"),dict(CLAIM,op="heartbeat",generation=True)]
        for path in ["../../CONTROL.json","research/math-fleet/workers/w19/../CONTROL.json",
                     "research/math-fleet/workers/w19/a$(invalid).md","research/math-fleet/workers/w20/X"]:
            bad.append(dict(CLAIM,op="heartbeat",generation=5,checkpoint=dict(CHECKPOINT,path=path)))
        for q in bad:
            with self.subTest(q=q),self.assertRaises(r.Refusal):r.request(json.dumps(q).encode())

    def test_pinned_planner_and_unrelated_checkpoint(self):
        self.s.trees[r.PLANNER_HEAD][r.PLANNER_PATH]+=b"\n"
        with self.assertRaisesRegex(r.Refusal,"pin"):
            self.s.run(CLAIM)
        self.s=Sim()
        q=dict(CLAIM,op="heartbeat",generation=5,checkpoint=dict(CHECKPOINT,commit="0"*40))
        with self.assertRaisesRegex(r.Refusal,"worker history"):
            self.s.run(q)
        self.assertFalse(self.s.writes)

    def test_fixed_graphql_shape(self):
        class Capture(r.GitHub):
            def http(self,path,payload=None):
                self.path,self.payload=path,payload
                return {"data":{"createCommitOnBranch":{"commit":{"oid":HEAD}}}}
        v=Capture("dummy-local-simulation");v.append(HEAD,b"original bytes","heartbeat","receipt")
        i=v.payload["variables"]["i"]
        self.assertEqual(v.path,"/graphql")
        self.assertEqual(i["expectedHeadOid"],HEAD)
        self.assertEqual(i["branch"],{"repositoryNameWithOwner":r.REPOSITORY,"branchName":r.OPS})
        self.assertEqual(i["fileChanges"],{"additions":[{"path":r.CONTROL,
                                                       "contents":base64.b64encode(b"original bytes").decode()}]})
        self.assertNotIn("force",v.payload["query"])


    def test_post_write_legacy_move_remains_visible(self):
        def moved(s):
            state = json.loads(data("legacy.json"))
            state["revision"] += 1
            s.new(r.LEGACY, {r.OLD_CONTROL:json.dumps(state).encode()}, "legacy changed independently")
        self.s.after = moved
        status, rec = self.s.run(CLAIM)
        self.assertEqual(status, "applied_legacy_moved")
        self.assertEqual(len(self.s.writes), 1)
        self.assertNotEqual(rec["attempts"][0]["legacy_head"], rec["attempts"][0]["legacy_head_after_write"])

    def test_committed_then_superseded(self):
        def superseded(s):
            st=json.loads(s.trees[s.head(r.OPS)][r.CONTROL])
            st["tasks"][r.KEY].update(run_id="other-worker",generation=6)
            st["revision"]+=1
            s.new(r.OPS,{r.CONTROL:json.dumps(st).encode()},"newer registry state")
        self.s.after=superseded
        status,rec=self.s.run(CLAIM)
        self.assertEqual(status,"applied_but_superseded")
        self.assertEqual(rec["attempts"][0]["confirmation"]["observed_task"]["generation"],6)

    def test_prior_success_with_new_legacy_owner_is_no_grant(self):
        sha=self.s.put(CLAIM)
        self.assertEqual(self.s.run(CLAIM,sha)[0],"applied")
        old=json.loads(data("legacy.json"))
        old["targets"][r.TASK]={"lease":{"expires_at":"2026-12-04T12:20:00Z"}}
        self.s.new(r.LEGACY,{r.OLD_CONTROL:json.dumps(old).encode()},"new legacy owner")
        status,rec=self.s.run(CLAIM,sha,attempt_no=2)
        self.assertEqual(status,"applied_but_no_current_ownership")
        self.assertEqual(rec["attempts"][0]["current_ownership_decision"]["status"],"legacy_owned")
        self.assertEqual(len(self.s.writes),1)

    def test_forged_history_marker(self):
        sha=self.s.put(CLAIM)
        self.s.new(r.OPS,{},"W19-Inbox-Commit: "+sha)
        with self.assertRaisesRegex(r.Refusal,"envelope"):
            self.s.run(CLAIM,sha)
        self.assertFalse(self.s.writes)

    def test_other_task_output_rejected(self):
        _,rec=self.s.run(dict(CLAIM,op="diagnostic"))
        dec=dict(rec["attempts"][0]["planner_decision"])
        content=json.loads(dec["content"])
        content["tasks"]["other:abc"]={}
        dec["content"]=json.dumps(content)
        dec["new_blob"]=r.git_blob(dec["content"].encode())
        with self.assertRaisesRegex(r.Refusal,"another task"):
            r.checked_delta(data("operations.json"),dec,CLAIM)

    def test_validated_github_blob_and_no_redirect(self):
        class Blob(r.GitHub):
            def rest(self,suffix):
                self.assertion = suffix
                return {"path":r.CONTROL,"type":"file","sha":self.sha,"size":4,"encoding":"base64","content":"Y W\nJjZA=="}
        b=Blob("test")
        b.sha=r.git_blob(b"abcd")
        self.assertEqual(b.file(HEAD,r.CONTROL),(b.sha,b"abcd"))
        self.assertEqual(b.assertion,"/contents/"+r.CONTROL+"?ref="+HEAD)
        b.sha="0"*40
        with self.assertRaisesRegex(r.Refusal,"hash mismatch"):
            b.file(HEAD,r.CONTROL)
        self.assertIsNone(r.NoRedirect().redirect_request(None,None,302,"",{},"https://other.invalid/"))

    def test_actions_entry_and_mixed_diff_refusal(self):
        with tempfile.TemporaryDirectory() as temp:
            out = Path(temp)/"step-output"
            ep = Path(temp)/"event.json"
            receipt=Path(temp)/"w19-relay/receipt.json"
            self.s.put(CLAIM)
            def invoke(q, mode, files):
                before=self.s.refs[r.INBOX]
                sha=self.s.put(q)
                ep.write_text(json.dumps({"after":sha,"before":before,"ref":"refs/heads/"+r.INBOX,
                                          "deleted":False,"created":False,"forced":False}))
                self.s.rest=lambda suffix:{"files":[{"filename":name,"status":"modified"} for name in files]}
                env={"GITHUB_TOKEN":"local-test-credential-value","RUNNER_TEMP":temp,"GITHUB_OUTPUT":str(out),
                     "GITHUB_REPOSITORY":r.REPOSITORY,"GITHUB_REF":"refs/heads/"+r.INBOX,"GITHUB_EVENT_NAME":"push",
                     "GITHUB_EVENT_PATH":str(ep),"GITHUB_SHA":sha,"GITHUB_RUN_ATTEMPT":"1"}
                with patch.dict(os.environ,env),patch.object(sys,"argv",["relay",mode]),patch.object(r,"GitHub",return_value=self.s):
                    code=r.main()
                artifact=receipt.read_text()
                self.assertNotIn(env["GITHUB_TOKEN"],artifact)
                return code,json.loads(artifact)
            code,diag=invoke(dict(CLAIM,op="diagnostic"),"inspect",[r.REQUEST,".github/workflows/initial.yml"])
            self.assertEqual((code,diag["outcome"]),(0,"diagnostic"))
            self.assertFalse(out.exists())
            self.assertFalse(self.s.writes)
            code,receipt1=invoke(CLAIM,"inspect",[r.REQUEST])
            self.assertEqual((code,receipt1["outcome"],out.read_text()),(0,"validated","mutate=true\n"))
            code,receipt2=invoke(CLAIM,"apply",[r.REQUEST,r.CONTROL])
            self.assertEqual((code,receipt2["outcome"]),(1,"refused"))
            self.assertFalse(self.s.writes)

    def test_local_git_expected_parent_and_tree(self):
        with tempfile.TemporaryDirectory() as temp:
            env={**os.environ,"GIT_AUTHOR_NAME":"w19-test","GIT_COMMITTER_NAME":"w19-test",
                 "GIT_AUTHOR_EMAIL":"w19@example.invalid","GIT_COMMITTER_EMAIL":"w19@example.invalid",
                 "GIT_CONFIG_NOSYSTEM":"1","GIT_CONFIG_GLOBAL":os.devnull}
            def git(*args, raw=None,check=True):
                run=subprocess.run(["git","-C",temp,*args],input=raw,stdout=subprocess.PIPE,
                                   stderr=subprocess.PIPE,env=env,check=check)
                return run.stdout.decode().strip() if check else run.returncode
            git("init","-q")
            f=Path(temp)/r.CONTROL
            f.parent.mkdir(parents=True)
            f.write_bytes(data("operations.json"))
            other=Path(temp)/"separate.md"
            other.write_bytes(b"unrelated checked content")
            git("add","--",r.CONTROL,"separate.md")
            git("commit","-qm","exact immutable registry bytes")
            parent=git("rev-parse","HEAD")
            self.assertEqual(git("rev-parse",parent+":"+r.CONTROL),OPS_BLOB)
            _,rec=self.s.run(dict(CLAIM,op="diagnostic"))
            dec=rec["attempts"][0]["planner_decision"]
            f.write_bytes(dec["content"].encode())
            git("add","--",r.CONTROL)
            tree=git("write-tree")
            child=git("commit-tree",tree,"-p",parent,"-m","atomic local simulation")
            ref="refs/heads/agent-operations"
            git("update-ref",ref,parent)
            git("update-ref",ref,child,parent)
            self.assertNotEqual(git("update-ref",ref,child,parent,check=False),0)
            self.assertEqual(git("rev-parse",child+"^"),parent)
            self.assertEqual(git("diff-tree","--no-commit-id","--name-only","-r",parent,child),r.CONTROL)
            self.assertEqual(git("rev-parse",child+":"+r.CONTROL),dec["new_blob"])
            self.assertEqual(git("rev-parse",child+":separate.md"),git("rev-parse",parent+":separate.md"))


if __name__=="__main__":
    unittest.main(verbosity=2)
