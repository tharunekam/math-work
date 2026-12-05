"""Render the one binding workflow only for the successful pinned bounded numerical run."""
import argparse
import json
from pathlib import Path
import re

p = argparse.ArgumentParser()
p.add_argument("run",type=Path)
p.add_argument("artifacts",type=Path)
p.add_argument("template",type=Path)
p.add_argument("output",type=Path)
args = p.parse_args()
run = json.loads(args.run.read_bytes())
assert run["id"] == 47512136991 and run["status"] == "completed" and run["conclusion"] == "success"
assert run["head_branch"] == "research/math-fleet/w117-chunks"
assert run["head_sha"] == "63b27edae5ef7c1ee69005e8f3e09673a09f55af"
assert run["path"] == ".github/workflows/w117-ap-bounded.yml"
artifacts = json.loads(args.artifacts.read_bytes())["artifacts"]
artifact, = [a for a in artifacts if a["name"]=="w117-checked-ap256-bounded-template" and not a["expired"]]
assert artifact["workflow_run"]["id"] == run["id"] and artifact["workflow_run"]["head_sha"] == run["head_sha"]
digest = artifact["digest"].removeprefix("sha256:")
assert re.fullmatch(r"[0-9a-f]{64}",digest) and int(artifact["id"])>0
text = args.template.read_text()
for tag,value in {"@NUMERIC_ID@":str(artifact["id"]),"@NUMERIC_SHA@":digest,"@NUMERIC_HEAD@":run["head_sha"]}.items():
    assert text.count(tag)==1
    text=text.replace(tag,value)
args.output.write_text(text)
print(json.dumps({"run":run["id"],"head":run["head_sha"],"artifact":artifact["id"],"archive_sha256":digest}))
