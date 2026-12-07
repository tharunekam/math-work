"""Prepare the full input using bounded memory while decoding the signed primary stream."""
from pathlib import Path
import gzip
import hashlib
import json
import sys

n=int(sys.argv[1])
source,release,dest=map(Path,sys.argv[2:])
expected={6:(922,20229,517001,"64a1448ddc027ed1464551385f9f41b9531724b55dfa5941dcc56625daca9fab"),7:(20229,4667,10065,"c47aea92412ce3a73d6267934421489d3a283b7b00cde6b592d15fcc743652f3")}
low,high,neg,digest=expected[n]
dest.mkdir(exist_ok=True,parents=True)
def encode(row): return "".join(map(str,row))+"\n"
for level,count in [(n-1,low),(n,high)]:
    v=json.loads((source/f"L{level}.json").read_bytes())
    assert v["n"]==level and v["count"]==len(v["patterns"])==count
    (dest/f"L{level}.tsv").write_text("".join(map(encode,v["patterns"])))
with release.open("rb") as raw:
    assert hashlib.file_digest(raw,"sha256").hexdigest()==digest
with (dest/f"negative{n}.tsv").open("w") as out, gzip.open(release,"rt") as raw:
    hits=0
    for line in raw:
        record=json.loads(line)
        assert record["n"]==n
        out.write(encode(record["pattern"]))
        hits+=1
    assert hits==neg
