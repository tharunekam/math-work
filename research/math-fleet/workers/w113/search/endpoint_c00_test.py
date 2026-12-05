"""Regression checks for frozen C00 successor ownership, arithmetic and transfer barriers."""
import copy
import json
import lzma
from pathlib import Path
import tempfile
import unittest

import endpoint_frontier as ep
import endpoint_c00_capture as capture
import endpoint_c00_successor as su


class TransferTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.temp = tempfile.TemporaryDirectory()
        cls.tmp = Path(cls.temp.name)
        ep.load_inputs(cls.tmp)
        cls.base = ep.read_base(cls.tmp, 0)
        cls.prior = {old: ep.blank(cls.base, old) for old in ep.SHARDS}
        cls.sha = "a" * 64

    @classmethod
    def tearDownClass(cls):
        cls.temp.cleanup()

    def test_disjoint_complete_ownership(self):
        roots = set()
        for old in ep.SHARDS:
            for part in range(su.PARTS):
                state = su.empty(self.prior, self.sha, old, part)
                report = su.verify_slice(self.base, self.prior, self.sha, old, part, state)
                self.assertEqual(report["open_leaves"], len(self.prior[old]["pending"][part::6]))
                self.assertTrue(roots.isdisjoint(state["pending"]))
                roots.update(state["pending"])
        self.assertEqual(roots, set(self.base["pending"]))

    def test_concentrated_terminal_frontier_uses_every_runner_once(self):
        previous={i:dict(self.prior[i],pending=[]) for i in ep.SHARDS}
        previous[3]=self.prior[3]
        jobs=su.allocation(previous)
        self.assertEqual(len(jobs),24)
        self.assertTrue(all(old==3 for old,part,sub,width in jobs))
        assigned=set()
        for old,part,sub,width in jobs:
            roots=su.empty(previous,self.sha,old,part,sub,width)["pending"]
            self.assertTrue(roots and assigned.isdisjoint(roots))
            assigned.update(roots)
        self.assertEqual(assigned,set(previous[3]["pending"]))
        for part in range(su.PARTS):
            slots=[k for k in jobs if k[1]==part]
            states=[su.empty(previous,self.sha,*k) for k in slots]
            first=states[0]["pending"].pop(0)
            states[0]["nodes"][first]={"kind":"split","mask":217}
            states[0]["pending"] += [first+"0",first+"1"]
            merged=su.stitch(self.base,previous,self.sha,3,part,states)
            carried=su.stitch(self.base,previous,self.sha,3,part,[None,*states[1:]],merged)
            self.assertEqual(merged["nodes"],carried["nodes"])
            with self.assertRaises(ValueError):
                su.stitch(self.base,previous,self.sha,3,part,list(reversed(states)))

    def test_partial_and_refined_union(self):
        before = ep.replay(self.base, self.prior, self.tmp)
        no_updates = su.aggregate(self.base, self.prior, self.sha, {}, self.tmp)
        for key in ("closed_leaves","open_leaves","whole_cell","exact_endpoint_policies","coefficient_equalities"):
            self.assertEqual(no_updates[key], before[key])
        state = su.empty(self.prior, self.sha, 0, 0)
        path = state["pending"].pop(0)
        state["nodes"][path] = {"kind": "split", "mask": 19}
        state["pending"].extend((path + "0", path + "1"))
        after = su.aggregate(self.base,self.prior,self.sha,{(0,0):state},self.tmp)
        self.assertEqual(after["open_leaves"], before["open_leaves"]+1)
        self.assertEqual(after["closed_leaves"], before["closed_leaves"])
        self.assertFalse(after["whole_cell"])
        with self.assertRaises(ValueError):
            su.verify_slice(self.base,self.prior,self.sha,0,1,state)
        for invalid in ("missing_child", "unreachable", "incorrect_transfer"):
            bad = copy.deepcopy(state)
            if invalid == "missing_child":
                bad["pending"].pop()
            elif invalid == "unreachable":
                bad["nodes"]["unowned"] = {"kind":"split","mask":19}
            else:
                bad["transfer_sha256"]="x"
            with self.assertRaises(ValueError):
                su.verify_slice(self.base,self.prior,self.sha,0,0,bad)
        bad = copy.deepcopy(state)
        bad["nodes"][path]={"kind":"empty","dual":[]}
        bad["pending"]=[p for p in bad["pending"] if p not in (path+"0",path+"1")]
        with self.assertRaises((AssertionError,ValueError)):
            su.verify_slice(self.base,self.prior,self.sha,0,0,bad)

    def test_attestation_and_exact_bytes(self):
        manifest={"schema":1,"kind":"offline-fixture","source_run":su.SOURCE_RUN,"source_attempt":1,
                  "parts_per_shard":su.PARTS,"frozen_sha256":ep.FROZEN_SHA,"producers":[]}
        for old,d in self.prior.items():
            path=Path("endpoint-results")/ep.state_file(0,old).name
            raw=lzma.compress(ep.encode(d),preset=1)
            ep.atomic(self.tmp/path,raw)
            manifest["producers"].append({"shard":old,"job_id":su.PREDECESSORS[old],"source_path":str(path),
                "source_sha256":ep.digest(raw),"source_blob":su.blob(raw),"nodes":len(d["nodes"]),
                "open_leaves":len(d["pending"]),"ordered_pending_sha256":ep.digest(ep.encode(d["pending"]))})
        f=self.tmp/su.TRANSFER
        ep.atomic(f,ep.encode(manifest))
        with self.assertRaises(ValueError):
            su.load_transfer(f,self.base,self.tmp)
        _,prior=su.load_transfer(f,self.base,self.tmp,require_live=False)
        self.assertEqual(prior,self.prior)
        manifest["producers"][0]["source_sha256"]="0"*64
        ep.atomic(f,ep.encode(manifest))
        with self.assertRaises(ValueError):
            su.load_transfer(f,self.base,self.tmp,require_live=False)

    def test_live_producers_block_handoff(self):
        run={"id":su.SOURCE_RUN,"head_sha":capture.LAUNCH,"workflow_id":capture.WORKFLOW,"head_branch":capture.BRANCH}
        jobs={"jobs":[{"id":jid,"name":f"search (0, {k})","status":"completed","conclusion":"success",
                       "completed_at":"fixture"} for k,jid in su.PREDECESSORS.items()]}
        self.assertEqual(len(capture.terminal_jobs(run,jobs)),4)
        jobs["jobs"][1].update(status="in_progress",conclusion=None,completed_at=None)
        with self.assertRaises(ValueError):
            capture.terminal_jobs(run,jobs)

class HandoffTest(unittest.TestCase):
    def test_single_publication_and_alternative(self):
        import os
        import subprocess
        from unittest.mock import patch
        import endpoint_c00_handoff as hand
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory); repo=path/"checkout"; remote=path/"remote.git"
            subprocess.run(["git","init","--quiet","--bare",str(remote)], check=True)
            subprocess.run(["git","init","--quiet","-b","research/math-fleet/w113",str(repo)], check=True)
            candidate=path/"candidate";candidate.mkdir();out=path/"receipts";out.mkdir()
            ep.atomic(candidate/su.TRANSFER,b'{"schema":1}')
            ep.atomic(candidate/"endpoint-c00-seeds"/"example.xz",b"fixture")
            cwd=os.getcwd()
            try:
                os.chdir(repo)
                ep.git("config","user.name","C00 test");ep.git("config","user.email","test@example.invalid")
                ep.git("remote","add","origin",remote)
                ep.git("commit","--allow-empty","-m","base")
                ep.git("push","--quiet","origin","HEAD:"+ep.WORKER_REF)
                with patch.dict(os.environ,{"GITHUB_RUN_ID":"19"}):
                    with patch.object(hand,"original_complete",return_value=True):
                        self.assertIsNone(hand.publish_candidate(candidate,out))
                        self.assertIsNone(ep.load_at(ep.remote_head(),hand.OUTDIR/su.TRANSFER))
                    with patch.object(hand,"original_complete",return_value=False):
                        commit=hand.publish_candidate(candidate,out)
                        self.assertEqual(commit,ep.remote_head())
                        self.assertEqual(ep.load_at(commit,hand.OUTDIR/"endpoint-c00-seeds/example.xz"),b"fixture")
                        self.assertEqual(commit,hand.publish_candidate(candidate,out))
                with patch.dict(os.environ,{"GITHUB_RUN_ID":"20"}):
                    self.assertIsNone(hand.publish_candidate(candidate,out))
                    self.assertEqual(commit,ep.remote_head())
            finally:
                os.chdir(cwd)

    def test_terminal_zip_capture_preserves_richer_final_state(self):
        import io
        import subprocess
        from types import SimpleNamespace
        import zipfile
        with tempfile.TemporaryDirectory() as tmp:
            work=Path(tmp);seed=work/"base";seed.mkdir()
            ep.load_inputs(seed);base=ep.read_base(seed,0)
            repo=work/"public";repo.mkdir()
            def git(*args):
                return subprocess.check_output(["git","-C",str(repo),*map(str,args)],stderr=subprocess.DEVNULL)
            git("init","--quiet");git("config","user.name","fixture");git("config","user.email","test@example.invalid")
            evidence=work/"evidence";evidence.mkdir();artifacts=[];jobs=[]
            run={"id":su.SOURCE_RUN,"workflow_id":capture.WORKFLOW,"head_sha":capture.LAUNCH,
                 "head_branch":capture.BRANCH,"run_attempt":1}
            for k in ep.SHARDS:
                target=ep.state_file(0,k);durable=ep.blank(base,k)
                ep.atomic(repo/target,lzma.compress(ep.encode(durable),preset=1))
                richer=copy.deepcopy(durable)
                if k==0:
                    path=richer["pending"].pop()
                    richer["nodes"][path]={"kind":"split","mask":37}
                    richer["pending"].extend((path+"0",path+"1"))
                raw=lzma.compress(ep.encode(richer),preset=1);buffer=io.BytesIO()
                receipt={"shards":[{} for _ in ep.SHARDS]}
                receipt["shards"][k]={"new_nodes":len(richer["nodes"]),"remaining_leaves":len(richer["pending"])}
                with zipfile.ZipFile(buffer,"w") as z:
                    z.writestr(target.name,raw);z.writestr("replay.json",ep.encode(receipt))
                zipped=buffer.getvalue();fid=20+k;ep.atomic(evidence/f"{fid}.zip",zipped)
                artifacts.append({"id":fid,"name":f"endpoint-cell0-shard{k}-1","size_in_bytes":len(zipped),
                    "digest":"sha256:"+ep.digest(zipped),"workflow_run":run})
                jobs.append({"id":su.PREDECESSORS[k],"name":f"search (0, {k})","status":"completed",
                             "conclusion":"success","completed_at":"fixture"})
            git("add",".");git("commit","--quiet","-m","preserved predecessor baseline")
            for key,value in (("run",run),("jobs",{"jobs":jobs}),("artifacts",{"artifacts":artifacts})):
                ep.atomic(evidence/f"{key}.json",ep.encode(value))
            output=work/"capture"
            capture.collect(SimpleNamespace(evidence=evidence,output=output,repo=repo,ref="HEAD"))
            manifest=json.loads((output/su.TRANSFER).read_bytes())
            self.assertEqual(manifest["verified_baseline"]["open_leaves"],len(base["pending"])+1)
            self.assertTrue(manifest["producers"][0]["source_path"].startswith("endpoint-c00-seeds/"))
            for k,record in enumerate(manifest["producers"]):
                f=output/record["source_path"]
                if not f.exists():ep.atomic(f,(repo/ep.state_file(0,k)).read_bytes())
            _,loaded=su.load_transfer(output/su.TRANSFER,base,output)
            self.assertEqual(len(loaded[0]["nodes"]),1)
            artifacts[0]["digest"]="sha256:"+"0"*64
            ep.atomic(evidence/"artifacts.json",ep.encode({"artifacts":artifacts}))
            with self.assertRaises(ValueError):
                capture.collect(SimpleNamespace(evidence=evidence,output=work/"rejected",repo=repo,ref="HEAD"))

    def test_live_source_waits_and_completed_alternative_suppresses(self):
        import endpoint_c00_handoff as hand
        from unittest.mock import patch
        js={"jobs":[{"id":i,"name":f"search (0, {k})","status":"in_progress"} for k,i in su.PREDECESSORS.items()]}
        alt={"jobs":[{"name":f"Cell 0 original node {n}","status":"completed"} for n in hand.TERMINALS]}
        with tempfile.TemporaryDirectory() as temp:
            with patch.object(capture,"get",side_effect=(js,alt)),patch.object(ep,"remote_head",return_value="a"),patch.object(hand,"original_sources",return_value={}),patch.object(hand,"original_complete",return_value=True):
                self.assertEqual(hand.wait_until_quiescent(Path(temp)),(None,None))


if __name__=="__main__":
    unittest.main()
