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


if __name__=="__main__":
    unittest.main()
