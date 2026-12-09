"""Repack existing, ordered manifests after a locally reviewed source change."""
import argparse
import hashlib
import json
from pathlib import Path
import zipfile

here = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("workspace", type=Path)
args = parser.parse_args()
workspace = args.workspace.resolve()
inputs = {}
manifests = {}
for case in ("h1","h2"):
    manifest = json.loads((here / (case+"-sources.json")).read_bytes())
    forest = {m["name"]:m["sha256"] for m in manifest.get("forest_modules", [])}
    for record in manifest["modules"]:
        name = record["name"]
        data = (workspace / record["source"]).read_bytes()
        digest = hashlib.sha256(data).hexdigest()
        if name in forest and forest[name] != digest:
            raise ValueError(f"{name} differs from its verified forest manifest")
        if name in inputs and data != inputs[name]:
            raise ValueError(f"{name} differs between cases")
        inputs[name] = data
        record["sha256"] = digest
    manifests[case] = manifest
for case, manifest in manifests.items():
    (here/(case+"-sources.json")).write_text(json.dumps(manifest,indent=2)+"\n")
with zipfile.ZipFile(here/"research-sources.zip","w") as archive:
    for name,data in inputs.items():
        entry = zipfile.ZipInfo(name + ".lean", date_time=(2026,12,9,0,0,0))
        entry.compress_type = zipfile.ZIP_DEFLATED
        archive.writestr(entry,data)
pins = json.loads((here/"pins.json").read_bytes())
pins["bundle_sha256"] = hashlib.sha256((here/"research-sources.zip").read_bytes()).hexdigest()
pins["manifest_sha256"] = {c:hashlib.sha256((here/(c+"-sources.json")).read_bytes()).hexdigest() for c in manifests}
(here/"pins.json").write_text(json.dumps(pins,indent=2)+"\n")
