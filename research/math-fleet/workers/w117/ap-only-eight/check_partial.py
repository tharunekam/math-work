"""Replay every source/object receipt in one completed bounded artifact against the original cut expressions."""
import argparse
import hashlib
import json
from pathlib import Path
import tempfile
import zipfile
from split_numeric import parts, declarations, check_mod, read_basis

p=argparse.ArgumentParser()
for arg in ("basis","archive","shard","job","artifact","digest","output"):
    p.add_argument(arg)
args=p.parse_args()
raw=Path(args.archive).read_bytes()
digest=hashlib.sha256(raw).hexdigest()
assert digest==args.digest.removeprefix("sha256:")
index=int(args.shard)
assert 0<=index<16
name=f"APShard{index:02}"
basis=read_basis(Path(args.basis))
src=basis.read(name+".lean").decode()
expected=[i for i,_ in declarations(src)]
with tempfile.TemporaryDirectory() as tmp:
    folder=Path(tmp)
    with zipfile.ZipFile(args.archive) as arc:
        for n in arc.namelist():
            assert Path(n).name==n and n.startswith(name)
            (folder/n).write_bytes(arc.read(n))
    results={}
    split=folder/(name+"-split.json")
    if split.exists():
        blocks,facade=parts(name,src)
        m=json.loads(split.read_bytes())
        assert m["name"]==name and m["mode"]=="split" and m["cuts"]==expected and m["blocks"]==list(blocks)
        assert m["original_source_sha256"]==hashlib.sha256(src.encode()).hexdigest()
        for n,s in [*blocks.items(),(name,facade)]:
            results[n]=check_mod(folder,n,s,"63b27edae5ef7c1ee69005e8f3e09673a09f55af")
    else:
        results[name]=check_mod(folder,name,src,"e4beba402c4a91aa744298ff521a2a496f78160f")
doc={"run":47512136991,"job":int(args.job),"shard":f"{index:02}","cuts":len(expected),"all_cut_indices":expected,
     "artifact":int(args.artifact),"archive_sha256":digest,"verified_receipts":results}
Path(args.output).write_text(json.dumps(doc,indent=2)+"\n")
print(json.dumps({"shard":doc["shard"],"cuts":doc["cuts"],"kernel_objects":len(results),
                  "seconds":round(sum(x["elapsed_seconds"] for x in results.values()),3)}))
