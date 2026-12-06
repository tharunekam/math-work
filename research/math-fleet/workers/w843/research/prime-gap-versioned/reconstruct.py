"""Rebuild the minimal pair of exponent-pair files from the pinned target-library adaptations."""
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

notices = json.loads((here/"attribution.json").read_bytes())


def retain_attribution(raw, member):
    text = raw.decode("utf-8")
    previous = notices["original_headers"][member]
    if text.count(previous) != 1:
        raise ValueError("original copyright header differs in " + member)
    text = text.replace(previous, notices["retained_header"])
    retained = []
    for module, item in notices["per_module"].items():
        heading = "/-! ## " + module + " -/"
        if heading not in text:
            continue
        if text.count(heading) != 1:
            raise ValueError("duplicate module section " + module)
        text = text.replace(heading, "/-! ## " + module + "\n\n" + item["attribution"] + "\n-/")
        retained.append(module)
    if retained != notices["public_members"][member]:
        raise ValueError("module provenance differs in " + member)
    return text.encode("utf-8")


for member in source_map["files"]:
    source = root/("prime-gap-packet" if member["source_tree"]=="complete" else "prime-gap-dependencies")
    name = member["member"]+".lean"
    raw = (source/name).read_bytes()
    assert len(raw)==member["input_bytes"] and sha256(raw).hexdigest()==member["input_sha256"]
    source_text = raw.decode("utf-8")
    lines = source_text.splitlines(keepends=True)
    starts = [0]
    for line in lines:
        starts.append(starts[-1]+len(line))
    previous = len(source_text)
    for point in member["sites"]:
        edit = changes[point["module"]]["edits"][point["edit"]]
        offset = starts[point["line"]-1]+point["column"]
        end = offset+len(edit["old"])
        if end > previous or source_text[offset:end] != edit["old"]:
            raise ValueError("positional source mismatch in "+name)
        source_text = source_text[:offset]+edit["new"]+source_text[end:]
        previous = offset
    raw = source_text.encode("utf-8")
    assert len(raw)==member["output_bytes"] and sha256(raw).hexdigest()==member["output_sha256"]
    if member["source_tree"]=="shorter":
        raw = retain_attribution(raw, member["member"])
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
