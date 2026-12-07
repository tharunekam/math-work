"""Independently replay immutable lease proposals using the pinned original planner."""
import hashlib
import json
from pathlib import Path
import subprocess
import sys
from urllib.parse import quote

manifest = json.loads(Path(sys.argv[1]).read_bytes())
output = Path(sys.argv[2]).resolve()
output.mkdir(parents=True, exist_ok=True)
repo = manifest["repository"]

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def blob(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()

def fetch_file(commit, path, expected):
    endpoint = "repos/" + repo + "/contents/" + quote(path, safe="/") + "?ref=" + commit
    raw = subprocess.check_output(["gh","api","-H","Accept: application/vnd.github.raw+json",endpoint])
    assert blob(raw) == expected, (commit,path,expected,blob(raw))
    return raw

src = manifest["planner"]
planner = output / "agent_claims.py"
planner.write_bytes(fetch_file(src["commit"],src["path"],src["git"]))
for entry in manifest["entries"]:
    directory = output / entry["name"]
    directory.mkdir(exist_ok=True)
    before = entry["before"]
    legacy = entry["legacy"]
    result = entry["result"]
    (directory / "modern.json").write_bytes(fetch_file(before["commit"],manifest["modern_path"],before["git"]))
    (directory / "legacy.json").write_bytes(fetch_file(legacy["commit"],manifest["legacy_path"],legacy["git"]))
    expected = fetch_file(result["commit"],manifest["modern_path"],result["git"])
    receipt = fetch_file(entry["worker"]["commit"],entry["worker"]["path"],entry["worker"]["git"])
    (directory / "original-receipt.json").write_bytes(receipt)
    action_path = directory / "action.json"
    action_path.write_text(json.dumps(entry["action"],sort_keys=True,indent=2) + "\n")
    command = [sys.executable,"-I",str(planner),"--state","modern.json","--action","action.json",
               "--head",before["commit"],"--blob",before["git"],"--legacy-state","legacy.json",
               "--legacy-head",legacy["commit"],"--legacy-blob",legacy["git"]]
    process = subprocess.run(command,cwd=directory,capture_output=True)
    (directory / "stdout").write_bytes(process.stdout)
    (directory / "stderr").write_bytes(process.stderr)
    assert process.returncode == 0 and not process.stderr, process.stderr.decode(errors="replace")
    proposal = json.loads(process.stdout)
    proposed = proposal["content"].encode()
    assert proposed == expected and proposal["new_blob"] == result["git"]
    metadata = {"command":command,"cwd":str(directory),"exit":process.returncode,
                "python":sys.version,"planner_git":src["git"],"before":before,"legacy":legacy,
                "expected":result,"proposed_sha256":sha(proposed),"worker_receipt_sha256":sha(receipt),
                "stdout_sha256":sha(process.stdout),"stderr_sha256":sha(process.stderr),"byte_identity":True}
    (directory / "verification.json").write_text(json.dumps(metadata,indent=2)+"\n")
    print("W51_REGISTRY_ORIGINAL",entry["name"],json.dumps(metadata,sort_keys=True),flush=True)
