"""Continue the archived v9 High search with the equivalent window evaluator."""
from argparse import Namespace
import argparse
import hashlib
import json
import os
from pathlib import Path
import signal
import sys
import tarfile

import durable_sharp_v9_residue as frozen
from durable_sharp_v9_residue import atomic_json, sha

BASE = Path(__file__).resolve().parent
ACCEL = BASE.parent / "search_acceleration"
sys.path.insert(0, str(ACCEL))
from candidate_window_v9 import WindowModel

DATA = BASE / "production_v9/high"
PREFIX = BASE / "v9_high_100000.tar.gz"
MANIFEST = BASE / "v9_100000.manifest.json"
MEMBER = "generator/runs_v9/high_1155_100k/checkpoint.json"


def versioned_config(old):
    config = dict(old)
    config["source"] = dict(old["source"],
        window_driver=sha(Path(__file__)), window=sha(ACCEL/"candidate_window_v9.py"),
        quantized_grid=sha(BASE/"quantized_cutoff_exact.py"))
    config["lineage"] = {
        "parent_manifest": sha(MANIFEST), "parent_entered": 100000,
        "parent_fleet_commit": "df09b350ea8e3e1db3e8d401fb1167a9034ee446",
        "equivalence_receipt": sha(ACCEL/"candidate_window_v9.full_replay.json"),
    }
    return config


def initialize():
    path = DATA/"checkpoint.json"
    if path.exists():
        return
    if sha(MANIFEST) != "adebc64833881183919e8becd257cac7faeb0eb7d1f7acef00b8310c7cfbfdce":
        raise ValueError("Prefix manifest differs")
    if sha(PREFIX) != "0e97482fa69d9e7b4c84d983eff597f198e5b01773441b9a6f0600c7b163097a":
        raise ValueError("Prefix archive differs")
    with tarfile.open(PREFIX,"r:gz") as archive:
        buffer = archive.extractfile(MEMBER).read()
    parent = json.loads(buffer)
    assert hashlib.sha256(buffer).hexdigest() == next(x["sha256"] for x in
        json.loads(MANIFEST.read_text())["archive_members"] if x["path"] == MEMBER)
    assert parent["entered_nodes"] == 100000 and parent["closed_nodes"] == 99977
    assert parent["current_log_bytes"] == 0 and "pending_seal" not in parent
    DATA.mkdir(parents=True,exist_ok=True)
    cfg = versioned_config(parent["config"])
    parent["config"] = cfg
    atomic_json(path, parent)
    atomic_json(DATA/"lineage.json",dict(config=cfg, prefix_archive_sha256=sha(PREFIX),
        prefix_checkpoint_sha256=hashlib.sha256(buffer).hexdigest(),
        archived_prefix_chunk_count=len(parent["sealed_chunks"]),
        prefix_trace=parent["trace_chain"]))


class ProductionDriver(frozen.Driver):
    @property
    def config(self):
        return self.configuration

    @config.setter
    def config(self, old):
        self.configuration = versioned_config(old)

    def __init__(self,args):
        super().__init__(args)
        self.model = WindowModel("high",(BASE/"SevenArith.snapshot.lean").read_text(),
            2**21,7,16,8,True,True,mersenne_odd_tail=True,mersenne_window=True,
            reserved_none=True,residue_modulus=1155)

    def enter(self,frame):
        X,N = frame["X"],frame["N"]
        self.model.max_depth = max(self.model.max_depth,frame["depth"])
        U,V = self.model.cutoff(X,self.model.params(X),N)
        children = self.model.live_children(N,U)
        frame.update(initialized=True,U=U,V=V,candidates=children,next_child=0,children=[])
        self.state["entered_nodes"] += 1
        digest = json.dumps([X,N,U,V],separators=(",",":")).encode()
        self.state["trace_chain"] = hashlib.sha256(bytes.fromhex(self.state["trace_chain"])+digest).hexdigest()

    def close(self,frame):
        milestone = frame["id"] in (38391,4,3,2,1,0)
        super().close(frame)
        if milestone:
            frozen.STOP = True


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--nodes",type=int,required=True)
    parser.add_argument("--seconds",type=float,default=48)
    opt=parser.parse_args()
    assert 0 < opt.seconds <= 50 and opt.nodes > 0
    initialize()
    args=Namespace(output=DATA,mode="high",seed_modulus=2**21,window_multiplier=16,
        cutoff_mantissa_bits=8,reserved_slot=True,three_path_mod3=True,zero_mod5=False,
        mersenne_odd_tail=True,mersenne_window=True,terminal_packing=False,
        reserved_singleton=False,reserved_none=True,residue_modulus=1155,
        max_new_nodes=opt.nodes,max_seconds=opt.seconds,chunk_nodes=1000)
    signal.signal(signal.SIGTERM,frozen.stop_requested)
    signal.signal(signal.SIGINT,frozen.stop_requested)
    ProductionDriver(args).run()


if __name__=="__main__":
    main()
