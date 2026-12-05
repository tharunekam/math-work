"""Reconstruct the single-file submission tree and re-run its exact upstream checker."""
import hashlib
import json
import os
from pathlib import Path
import subprocess

packet = Path(__file__).resolve().parent
ready = json.loads((packet / "READY_FOR_PUBLISH.json").read_text())
git_info = ready["prepared_git"]
root = Path(os.environ["GITHUB_WORKSPACE"])
checker, formal, output = (root / name for name in ("checker", "formal", "results"))
output.mkdir(exist_ok=True)

def git(*args):
    return subprocess.check_output(["git", "-C", checker, *args], text=True).strip()

path = ready["canonical_target"]
source = (packet.parent / Path(path).name).read_bytes()
assert git("rev-parse", "HEAD") == git_info["base"]
assert git("rev-parse", "HEAD:" + ready["known_prerequisite"]) == ready["prerequisite_blob"]
assert hashlib.sha256(source).hexdigest() == ready["source_sha256"]
dest = checker / path
dest.parent.mkdir(exist_ok=True)
assert not dest.exists()
dest.write_bytes(source)
git("add", "--sparse", "--", path)
assert git("diff", "--cached", "--name-status") == "A\t" + path
assert git("write-tree", "--missing-ok") == git_info["tree"]
assert git("rev-parse", ":" + path) == git_info["blob"]
print("Verified identical isolated submission tree", git_info["tree"], flush=True)
proc = subprocess.run(["bash", "tools/check.sh", path, str(output / "clean-verdict.json")],
                      cwd=checker, env={**os.environ, "OMA_FC": str(formal)})
verdict = json.loads((output / "clean-verdict.json").read_text())
assert proc.returncode == 0 and verdict["ok"] and verdict["verdict"] == "accepted"
assert verdict["theorem"] == "OMA.R_oeis_a401119_R1.main"
assert verdict["target"] == "type_of% @OMA.S_oeis_a401119.main"
record = dict(tree=git_info["tree"], base=git_info["base"], changed_paths=[path],
              sha256=ready["source_sha256"], exit=proc.returncode, verdict=verdict["verdict"])
(output / "clean-tree.json").write_text(json.dumps(record, indent=2) + "\n")
print(json.dumps(record), flush=True)
