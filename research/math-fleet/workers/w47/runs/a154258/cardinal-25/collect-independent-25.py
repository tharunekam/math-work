"""Verify all 48 independent unrestricted odd-prime cover partitions."""
from itertools import product
from pathlib import Path
import json,sys

rows=[json.loads(f.read_text()) for f in Path(sys.argv[1]).glob("*.json")]
expected=set(product((0,1),range(-1,3),range(-1,5)))
assert len(rows)==len(expected) and {(x["parity"],x["three"],x["five"]) for x in rows}==expected
assert all(x["budget"]==25 and x["feasible"] is False for x in rows)
result=dict(height="1000000000000000",budget=25,free_capacity=4,
    scope="Independent unrestricted arbitrary-precision-bitset replay. Every odd prime is eligible.",
    source="93715ed1d89efab698fbc51b17bea98bdf38c808",driver="f141ba1219ef878973d5c7ac5ca0abcc44dcb836",
    command="python3 replay_partitions.py MATRIX PARITY 25 output-directory",
    validation=json.loads(Path(__file__).with_name("independent-validation.json").read_text()),parities=[])
for p in (0,1):
    block=sorted((x for x in rows if x["parity"]==p),key=lambda x:(x["three"],x["five"]))
    digest=("676ebb8de042ba2c0454c6113cb93ccb31585d2f9a66856e4b0e81eac823f51e","b01d8b0bc2c2bd1aebd7fcaeae1b51d9d14ea6919962fe5fafd5ce112c274ffb")[p]
    assert all(x["matrix"]==digest for x in block)
    result["parities"].append(dict(parity=p,points=(1126,1127)[p],matrix_sha256=digest,nodes=sum(x["nodes"] for x in block),shards=block))
print(json.dumps(result,indent=2))
