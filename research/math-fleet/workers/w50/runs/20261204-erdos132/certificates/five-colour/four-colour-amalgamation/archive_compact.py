"""Archive the replayable 6–10 site Euclidean classification after a completely green run."""
import hashlib
import json
from pathlib import Path
import subprocess
import sys

build,output=map(Path,sys.argv[1:])
digest=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
r=json.loads((output/"amalgamation-geometry-grade.json").read_text())
assert r["mode"]=="all" and r["finite_branches"]==23712
expected={"AmalgamationLevel"+str(n) for n in range(6,11)}
assert expected<={m["name"] for m in r["modules"]}
assert all(m["exit_code"]==0 for m in r["modules"])
for m in r["modules"]:
    assert digest(build/(m["name"]+".lean"))==m["source"]
    assert digest(build/(m["name"]+".olean"))==m["object"]
objects=sorted([p for p in build.iterdir() if p.suffix==".lean" or ".olean" in p.suffixes])
contents={p.name:digest(p) for p in objects}
manifest={"finite_branches":23712,"compiler":r["compiler"],"providers":r["providers"],
          "primary_release_sha256":r["release_sha256"],"objects_and_source":contents}
(output/"compact-classification.json").write_text(json.dumps(manifest,indent=2)+"\n")
(output/"compact-files.txt").write_text("\n".join(p.name for p in objects)+"\n")
subprocess.run(["tar","--zstd","-cf",str((output/"compact-classification.tar.zst").resolve()),
    "-C",str(build.resolve()),"-T",str((output/"compact-files.txt").resolve())],check=True)
