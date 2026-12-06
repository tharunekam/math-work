"""Replay two independently pinned W402 files against the same stock compiler."""
import base64
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import urllib.request

repo = "tharunekam/math-work"
commit = "3df9ce163b14fe945daf259bce427e418e6c57fd"
directory = "research/math-fleet/workers/w402/exact-witnesses"
files = {
    "SimpleCycleSearch": ("f5d4f6c0f00e369a094c0d6187e6fc604f32421e", "42a918d80d649397ac8813c842a3f321d0baf8ed7404a71f2fe1cd10c6c03be6"),
    "SmallWitnesses": ("b3eda09382f06c875efa9bd8e136f5112dc4c45e", "f8e24cea61fdf76cf352dc8d3e7bd2eded1227fc613cd0fc2b9e8f00bfe27086"),
}
out = Path(sys.argv[1]).resolve()
out.mkdir(parents=True, exist_ok=True)
version = subprocess.check_output(["lean", "--version"], text=True).strip()
assert "4.33.1" in version and "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version
names = {f"Erdos64.SmallWitness.graph{n}_{p}" for n in (19,20,21) for p in ("valid","degree","no_four_or_eight","sixteen")}
result = {"source_commit":commit, "workflow_source":os.environ["GITHUB_SHA"], "run":os.environ["GITHUB_RUN_ID"], "lean":version, "files":{}}
allow = {"propext","Classical.choice","Quot.sound"}
for module, (blob, sha256) in files.items():
    path = f"{directory}/{module}.lean"
    request = urllib.request.Request(f"https://api.github.com/repos/{repo}/contents/{path}?ref={commit}", headers={
        "Accept":"application/vnd.github+json", "Authorization":"Bearer "+os.environ["GH_TOKEN"],
        "User-Agent":"W51-original-W402-source-checker"})
    with urllib.request.urlopen(request, timeout=60) as response:
        obj = json.load(response)
    source = base64.b64decode(obj["content"])
    git = hashlib.sha1(b"blob "+str(len(source)).encode()+b"\0"+source).hexdigest()
    assert git == obj["sha"] == blob and hashlib.sha256(source).hexdigest() == sha256
    assert not re.search(rb"\b(?:sorry|admit|axiom|sorryAx|native_decide)\b", source)
    (out / (module+".lean")).write_bytes(source)
    argv = ["lean","-j1","--json","-o",module+".olean",module+".lean"]
    proc = subprocess.run(argv,cwd=out,env={**os.environ,"LEAN_PATH":str(out)},capture_output=True)
    (out / (module+".stdout")).write_bytes(proc.stdout)
    (out / (module+".stderr")).write_bytes(proc.stderr)
    data = [json.loads(line) for line in proc.stdout.splitlines()]
    diagnostics = [m for m in data if m.get("severity") in ("warning","error")]
    audit = {}
    for message in data:
        text = message.get("data","")
        m = re.fullmatch(r"'([^']+)' does not depend on any axioms",text)
        s = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]",text, re.S)
        if m or s:
            name = (m or s)[1]
            assert name not in audit
            audit[name] = [] if m else [a.strip() for a in s[2].split(",") if a.strip()]
    ole = out / (module+".olean")
    passed = (proc.returncode==0 and not proc.stderr and not diagnostics and
              set(audit)==(names if module=="SmallWitnesses" else set()) and
              all(set(ax)<=allow for ax in audit.values()) and ole.is_file() and ole.stat().st_size>0)
    result["files"][module] = {"path":path,"bytes":len(source),"git_blob":git,"sha256":sha256,
        "command":argv,"exit":proc.returncode,"diagnostics":diagnostics,"axioms":audit,
        "olean_sha256":hashlib.sha256(ole.read_bytes()).hexdigest() if ole.exists() else None,"passed":passed}
    (out/"receipt.json").write_text(json.dumps(result,indent=2)+"\n",encoding="utf-8")
    print(module, "exit", proc.returncode, "exports", len(audit), "passed", passed, flush=True)
    if not passed:
        print(proc.stdout.decode(errors="replace"), proc.stderr.decode(errors="replace"), flush=True)
        raise SystemExit(1)
