"""Rebuild the minimal pair of exponent-pair files from the four pinned proof repairs."""
from hashlib import sha256
import json
from pathlib import Path
import shutil
import sys

root, output = map(Path, sys.argv[1:])
here = root/"prime-gap-versioned"
source_map = json.loads((here/"source-map.json").read_bytes())
changes = json.loads((root/"critical-line/provider-adapters.json").read_bytes())
manifest = json.loads((here/"manifest.json").read_bytes())
output.mkdir(parents=True, exist_ok=True)

for member in source_map["files"]:
    source = root/("prime-gap-packet" if member["source_tree"]=="complete" else "prime-gap-dependencies")
    name = member["member"]+".lean"
    raw = (source/name).read_bytes()
    assert len(raw)==member["input_bytes"] and sha256(raw).hexdigest()==member["input_sha256"]
    for point in member["sites"]:
        edit = changes[point["module"]]
        old,new = edit["old"].encode(),edit["new"].encode()
        assert raw.count(old)==1 and raw[:raw.index(old)].count(b"\n")+1==point["line"]
        raw = raw.replace(old,new)
    assert len(raw)==member["output_bytes"] and sha256(raw).hexdigest()==member["output_sha256"]
    if member["source_tree"]=="shorter":
        assert raw==(here/name).read_bytes()
        (output/name).write_bytes(raw)
for key in ("Reduction","H1","H4"):
    source = root/("zero-density-shared" if key=="H4" else "prime-gap-packet")
    shutil.copyfile(source/(key+".lean"),output/(key+".lean"))
for key, item in manifest["sha256_utf8_files"].items():
    raw = (output/(key+".lean")).read_bytes()
    assert len(raw)==item["bytes"] and sha256(raw).hexdigest()==item["sha256"]
shutil.copyfile(here/"manifest.json",output/"manifest.json")
print(json.dumps({"checked":source_map["files"],"canonical":manifest["base"]}),flush=True)
