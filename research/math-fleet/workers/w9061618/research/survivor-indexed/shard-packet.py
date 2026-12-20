"""Transfer completed kernel pages without copying unrelated bank objects across shards."""
from argparse import ArgumentParser
from hashlib import sha256
import json
from pathlib import Path
from zipfile import ZipFile, ZIP_DEFLATED
import re

p=ArgumentParser(description=__doc__)
p.add_argument("action",choices=["pack","restore"])
p.add_argument("stage",type=Path)
p.add_argument("archive",type=Path)
p.add_argument("shard",type=int)
p.add_argument("--commit",required=True)
args=p.parse_args()
assert re.fullmatch("[0-9a-f]{40}",args.commit)
stage=args.stage
modules=json.loads((stage/f"page-{args.shard}-plan.json").read_bytes())["modules"]
assert modules and all(re.fullmatch("E19[A-Za-z0-9]+",m) for m in modules)
suffixes=["lean","olean","stdout","stderr","command","exit","build.json"]
names=[m+"."+s for m in modules for s in suffixes]
def digest(x):return sha256(x).hexdigest()
if args.action=="pack":
    contents={name:(stage/name).read_bytes() for name in names}
    for mod in modules:
        assert contents[mod+".exit"].strip()==b"0" and not contents[mod+".stderr"]
        binding=json.loads(contents[mod+".build.json"])
        assert binding["input"]["source"]==digest(contents[mod+".lean"])
        for ext,h in binding["output"].items():assert digest(contents[mod+"."+ext])==h
    manifest={"commit":args.commit,"shard":args.shard,"files":{n:digest(b) for n,b in contents.items()}}
    with ZipFile(args.archive,"w",ZIP_DEFLATED,compresslevel=3) as z:
        z.writestr("manifest.json",json.dumps(manifest,sort_keys=True))
        for n,b in contents.items():z.writestr(n,b)
else:
    with ZipFile(args.archive) as z:
        manifest=json.loads(z.read("manifest.json"))
        assert manifest["commit"]==args.commit and manifest["shard"]==args.shard
        assert set(z.namelist())=={"manifest.json",*names} and set(manifest["files"])==set(names)
        for name in names:
            b=z.read(name)
            assert digest(b)==manifest["files"][name]
            if name.endswith(".lean"):assert (stage/name).read_bytes()==b, name
            else:(stage/name).write_bytes(b)
print(args.action,args.shard,len(modules),"checked modules")
