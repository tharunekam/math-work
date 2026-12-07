"""Exercise the original null connection and stable-head REST fallback."""
from copy import deepcopy
import importlib.util
import json
from pathlib import Path

spec=importlib.util.spec_from_file_location("shard3",Path(__file__).with_name("shard3.py"))
mod=importlib.util.module_from_spec(spec)
spec.loader.exec_module(mod)
original={"number":17,"state":"OPEN","headRefOid":"a"*40,"baseRefName":"main","updatedAt":"2026-12-07","mergedAt":None}
detail={"head":{"sha":"a"*40},"base":{"sha":"b"*40},"changed_files":2}
files=[{"filename":"proofs/A.lean"},{"filename":"reductions/B.lean"}]

def reply(connection):
    return {"p17": dict(deepcopy(original),files=connection)}

for initial in (None,{"nodes":None},{"nodes":[None]}):
    mod.gql=lambda _:reply(initial)
    calls=[]
    def rest(args):
        route=args[0]
        calls.append(route)
        return json.dumps(files if "/files?" in route else detail).encode()
    mod.gh=rest
    result=mod.group([17])[0][1]
    assert result["full_changed_file_list"] and result["paths"]==[f["filename"] for f in files]
    assert len(calls)==3 and calls[0]==calls[2]

mod.gql=lambda _:reply({"nodes":[],"totalCount":0,"pageInfo":{"hasNextPage":False,"endCursor":None}})
mod.gh=lambda args: (_ for _ in ()).throw(AssertionError("valid empty connection used REST"))
assert mod.group([17])[0][1]["paths"]==[]

mod.gql=lambda body: (reply({"nodes":[{"path":"proofs/A.lean"}],"totalCount":2,
     "pageInfo":{"hasNextPage":True,"endCursor":"A"}}) if "after:" not in body else reply(None))
mod.gh=rest
assert mod.group([17])[0][1]["paths"]==[f["filename"] for f in files]

mod.gql=lambda _:reply(None)
mod.gh=lambda _:json.dumps(dict(detail,head={"sha":"c"*40})).encode()
try:
    mod.group([17])
except ValueError as error:
    assert "moved" in str(error)
else:
    raise AssertionError("a moved PR head was treated as a complete file list")
print("SIX PR file-connection regression cases passed")
