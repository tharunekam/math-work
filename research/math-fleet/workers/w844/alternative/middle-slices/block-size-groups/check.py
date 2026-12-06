"""Check both native block-size contributions after the stock checker accepts their reduction."""
import base64
import hashlib
import json
import os
import pathlib
import shlex
import subprocess
import sys
import time
from datetime import datetime, timezone

workspace = pathlib.Path(os.environ["GITHUB_WORKSPACE"])
worker = os.environ["GROUP_DIR"]
local = workspace / "work" / worker
canonical = workspace / "canonical"
results = workspace / "results"
results.mkdir(exist_ok=True)
part = int(os.environ["INTERVAL"])
assert part in (1, 2)
manifest = json.loads((local / "groups.json").read_text(encoding="utf-8"))
items = manifest["intervals"][part - 1]["files"]
base = os.environ["BASE"]
root = "OeisA247824.conjecture_2.R2.H4.R1.H1.R1"
original = "research/math-fleet/workers/w844"
ancestors = [
    (root + ".H4.R1", original + "/reductions", "1f55277f63deb7338ca87b396d3861d9edc8fc45"),
    (root + ".H4.R1.H4.R1", original + "/publication/next-eight/verification/oma-publication/reductions", "58259404c898148cc8ff9c4b7ca1b8c72705f553"),
    (root + ".H4.R1.H4.R1.H3.R1", original + "/components-partitioned/reductions", manifest["prerequisite"]),
]

def git(*args):
    return subprocess.check_output(["git", *args], cwd=canonical, text=True).strip()

def gitblob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()

def stage():
    assert git("rev-parse", "HEAD") == base
    assert git("rev-parse", base + ":reductions/" + root + ".lean") == "ef16c23edab3e656240a53630b59f6b570b7de88"
    git("config", "user.name", "github-actions[bot]")
    git("config", "user.email", "41898282+github-actions[bot]@users.noreply.github.com")
    for name, folder, expected in ancestors:
        source = workspace / "work" / folder / (name + ".lean")
        data = source.read_bytes()
        assert gitblob(data) == expected, name
        (canonical / "reductions" / (name + ".lean")).write_bytes(data)
    git("add", "--sparse", "--", "reductions")
    git("commit", "-qm", "Stage the three accepted exact A247824 reductions")
    for item in items:
        path = item["path"]
        data = (local / path).read_bytes()
        assert len(data) == item["bytes"] and hashlib.sha256(data).hexdigest() == item["sha256"], path
        dest = canonical / path
        dest.parent.mkdir(exist_ok=True)
        dest.write_bytes(data)
    git("add", "--sparse", "--", *(item["path"] for item in items))
    assert set(git("diff", "--cached", "--name-only").splitlines()) == {item["path"] for item in items}
    git("diff", "--cached", "--check")
    git("commit", "-qm", "Check the exact block-size reduction and its two proofs")
    (results / "clean-commit.txt").write_text(git("rev-parse", "HEAD") + "\n")
    (results / "clean.commit").write_bytes(subprocess.check_output(["git","cat-file","commit","HEAD"],cwd=canonical))

def archive(record, target):
    data = (json.dumps(record, indent=2) + "\n").encode()
    path = worker + "/verification/" + pathlib.Path(target).stem + "-" + os.environ["GITHUB_RUN_ID"] + "-" + os.environ["GITHUB_RUN_ATTEMPT"] + ".json"
    body = {"branch": "research/math-fleet/w844", "message": "A247824: record original block-size verdict for " + pathlib.Path(target).stem, "content": base64.b64encode(data).decode()}
    api = "repos/tharunekam/math-work/contents/" + path
    for retry in range(5):
        write = subprocess.run(["gh","api","--method","PUT",api,"--input","-"],input=json.dumps(body),text=True,capture_output=True)
        if write.returncode == 0:
            return
        read = subprocess.run(["gh","api",api+"?ref=research/math-fleet/w844","--jq",".sha"],text=True,capture_output=True)
        if read.returncode == 0 and read.stdout.strip() == gitblob(data):
            return
        time.sleep(2**retry)
    raise RuntimeError("Could not archive original checker outcome: " + write.stderr)

def check():
    overall = True
    shim = 'export PATH="/usr/bin:$PATH"\npython3() { command python3 -X utf8 "$@"; }\npwd() { builtin pwd -W "$@"; }\nexport -f python3 pwd\nexec bash "$@"'
    for i, item in enumerate(items):
        target = item["path"]
        out = results / str(i)
        out.mkdir(exist_ok=True)
        data = (canonical / target).read_bytes()
        assert hashlib.sha256(data).hexdigest() == item["sha256"]
        for name in ("lean-version.txt","clean-commit.txt","clean.commit","prewarm.json"):
            (out / name).write_bytes((results / name).read_bytes())
        (out / "proof-blob.txt").write_text(gitblob(data)+"\n")
        (out / "proof.sha256").write_text(item["sha256"]+"  "+target+"\n")
        lint = [sys.executable,"-X","utf8","-I","tools/lint.py",target,"data/catalog.json"]
        with (out / "lint.json").open("wb") as stdout, (out / "lint.stderr").open("wb") as stderr:
            status = subprocess.run(lint,cwd=canonical,stdout=stdout,stderr=stderr).returncode
        relative = pathlib.Path(os.path.relpath(out / "verdict.json",canonical)).as_posix()
        stock = [os.environ["WORKER_BASH"],"-c",shim,"w844-group-stock","tools/check.sh",target,relative]
        (out / "check-command.txt").write_text("OMA_FC="+shlex.quote(os.environ["OMA_FC"])+" "+shlex.join(stock)+"\n")
        if status == 0:
            print("Checking "+target,flush=True)
            with (out / "check.stdout").open("wb") as stdout, (out / "check.stderr").open("wb") as stderr:
                status = subprocess.run(stock,cwd=canonical,stdout=stdout,stderr=stderr).returncode
        (out / "check.exit").write_text(str(status)+"\n")
        files = {p.name:p.read_text(encoding="utf-8",errors="strict") for p in out.iterdir() if p.is_file()}
        verdict = json.loads(files.get("verdict.json","{}"))
        accepted = status == 0 and verdict.get("verdict") == "accepted"
        record = {"at":datetime.now(timezone.utc).isoformat(),"worker":os.environ["GITHUB_SHA"],"base":base,"formal_conjectures":os.environ["FCPIN"],"mathlib":os.environ["MATHPIN"],"target":target,"source_path":worker+"/"+target,"workflow_run":os.environ["GITHUB_RUN_ID"],"workflow_attempt":os.environ["GITHUB_RUN_ATTEMPT"],"accepted":accepted,"files":files}
        archive(record,target)
        print(json.dumps({"target":target,"accepted":accepted,"reason":verdict.get("reason")}),flush=True)
        overall = overall and accepted
        if i == 0 and not accepted:
            break
    return 0 if overall else 1

if sys.argv[1] == "stage":
    stage()
elif sys.argv[1] == "check":
    sys.exit(check())
else:
    raise ValueError("Expected stage or check")
