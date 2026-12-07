"""Compile and join every geometric prefix for the 45-site, population-21 left catalogue."""
from hashlib import sha256
from io import BytesIO
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from zipfile import ZipFile

HERE = Path(__file__).resolve().parent
WORKER = HERE.parents[2]
ORIGIN, PRIOR, EXE, BUILD, OUT, SUPPORT = map(lambda a: Path(a).resolve(), sys.argv[1:7])
STAGE = sys.argv[7]
CONFIG = json.loads((HERE / "input.json").read_text(encoding="utf-8"))
SUPPORT_SHA = CONFIG["support"]
assert subprocess.check_output(["git", "-C", SUPPORT, "rev-parse", "HEAD"], text=True).strip() == SUPPORT_SHA
ROOT = SUPPORT / CONFIG["prefix_folder"]
sys.path.insert(0, str(WORKER / "native/forty-with-fourteen-even/seed7576119"))
sys.path.insert(0, str(ORIGIN / "census"))
from fibre_archives import pack, restore
from project import VERSION, prepare

stock, base, original_sha, commands = prepare(ORIGIN, PRIOR, EXE, BUILD, OUT, foundations=())
RUN, SHA = os.environ["GITHUB_RUN_ID"], os.environ["GITHUB_SHA"]
BASE = {"run": RUN, "commit": SHA, "support": SUPPORT_SHA, "compiler": VERSION, "exit_status": 0}
PROVIDER = {"base_artifact": base["id"], "base_sha256": original_sha}
root_api = f"repos/tharunekam/math-work/actions/runs/{RUN}/artifacts?per_page=100"
inventory = {}
imports = []

def read_inventory():
    pages = json.loads(subprocess.check_output(["gh", "api", "--paginate", "--slurp", root_api]))
    for page in pages:
        for item in page["artifacts"]:
            if not item["expired"] and item["name"].startswith("left-prefix-"):
                assert item["name"] not in inventory
                inventory[item["name"]] = item

def take(kind):
    name = f"left-prefix-{kind}-{RUN}"
    if not inventory:
        read_inventory()
    item = inventory[name]
    wf = item.get("workflow_run")
    if wf is None:
        wf = json.loads(subprocess.check_output(["gh", "api", f"repos/tharunekam/math-work/actions/artifacts/{item['id']}"]))["workflow_run"]
    assert str(wf["id"]) == RUN and wf["head_sha"] == SHA
    data = subprocess.check_output(["gh", "api", f"repos/tharunekam/math-work/actions/artifacts/{item['id']}/zip"])
    digest = sha256(data).hexdigest()
    assert len(data) == item["size_in_bytes"] and item["digest"] == "sha256:" + digest
    with ZipFile(BytesIO(data)) as outer:
        assert outer.testzip() is None
        objs = [n for n in outer.namelist() if Path(n).name == "objects.zip"]
        assert len(objs) == 1
        payload = outer.read(objs[0])
    tmp = OUT / ("input-" + kind + ".zip")
    tmp.write_bytes(payload)
    meta = restore(tmp, BUILD, {**BASE, "kind": kind})
    tmp.unlink()
    imports.append({"kind": kind, "id": item["id"], "zip_sha256": digest,
                    "objects_sha256": sha256(payload).hexdigest(), "modules": len(meta["modules"])})
    return meta

if STAGE == "core":
    args = ["--core"]
    root = CONFIG["core_module"]
    exported = CONFIG["core_declaration"]
elif STAGE == "join":
    take("core")
    for i in range(128):
        take(f"range{i:03}")
    args = ["--join"]
    root = "LeftZddComplete"
    exported = "FourTermInterval.LeftZdd.all_physical_left"
else:
    if not re.fullmatch(r"range[0-9]{3}", STAGE):
        raise ValueError(STAGE)
    i = int(STAGE[5:])
    assert 0 <= i < 128
    take("core")
    args = ["--range", str(i)]
    root = f"LeftPrefixChunk{i:03}"
    exported = CONFIG["range_declaration"].format(i=i,lo=32768*i,hi=32768*(i+1))

before = {p.stem for p in BUILD.glob("*.lean")}
if STAGE == "core":
    for path in (WORKER / "native/outer-tail/lean/OuterTail14.lean",
                 WORKER / "native/portable21/high-near/NearHypergraph.lean",
                 WORKER / "native/portable21/high-near/HighNearCore.lean",
                 ROOT.parent / "capacity23/Width23Core.lean"):
        assert not (BUILD / path.name).exists(), path.name
        shutil.copyfile(path, BUILD / path.name)
cmd = [sys.executable, str(ROOT / "stock-prefix.py"), str(BUILD), *args]
proc = subprocess.run(cmd, capture_output=True, text=True)
(OUT / "emitter.log").write_text(proc.stdout + proc.stderr, encoding="utf-8")
proc.check_returncode()
fresh = {p.stem for p in BUILD.glob("*.lean")} - before
assert root in fresh, (root, sorted(fresh))
built = []
seen = set()
visiting = set()
def compile_new(name):
    if name in seen:
        return
    if name in visiting:
        raise ValueError("cyclic imports at " + name)
    visiting.add(name)
    source = (BUILD / (name + ".lean")).read_text(encoding="utf-8")
    for line in source.splitlines():
        line = line.strip()
        if line.startswith("import "):
            for dep in line[7:].split():
                if dep in fresh:
                    compile_new(dep)
    stock.kernel(BUILD, name)
    visiting.remove(name)
    seen.add(name)
    built.append(name)

compile_new(root)
for m in sorted(fresh - seen):
    compile_new(m)
axioms = stock.audit(BUILD, "AuditLeftPrefix", [(root, exported)])
files = []
for m in built:
    for p in BUILD.glob(m + ".*"):
        if p.name in {m + ".lean", m + ".olean"} or p.name.startswith(m + ".olean."):
            files.append(p)
    assert (BUILD / (m + ".olean")).is_file()
receipt = {**BASE, **PROVIDER, "kind": STAGE, "modules": built, "emitter": cmd,
           "commands": commands, "axioms": axioms, "dependencies": imports}
receipt["objects_sha256"] = pack(OUT / "objects.zip", files, {**BASE, "kind": STAGE, "modules": built})
(OUT / "verified.json").write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
