"""Restore the immutable, checked left and right components and prove the complete balanced theorem."""
from hashlib import sha256
from io import BytesIO
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from zipfile import ZipFile

HERE = Path(__file__).resolve().parent
WORKER = HERE.parents[2]
ORIGIN, PRIOR, EXE, BUILD, OUT, SUPPORT = map(lambda arg: Path(arg).resolve(), sys.argv[1:7])
pins = json.loads((HERE / "origins.json").read_bytes())
support_head = pins["board_bridge"]
assert subprocess.check_output(["git", "-C", SUPPORT, "rev-parse", "HEAD"], text=True).strip() == support_head
sys.path.insert(0, str(WORKER / "native/forty-with-fourteen-even/seed7576119"))
sys.path.insert(0, str(ORIGIN / "census"))
from project import VERSION, prepare
from fibre_archives import pack, restore

stock, base, base_hash, commands = prepare(ORIGIN, PRIOR, EXE, BUILD, OUT, foundations=())
receipt = {"commit": os.environ["GITHUB_SHA"], "run": os.environ["GITHUB_RUN_ID"], "compiler": VERSION,
           "base_artifact": base["id"], "base_sha256": base_hash, "board_bridge": support_head,
           "components": [], "commands": commands}
api = "repos/tharunekam/math-work/actions/"

def get(path):
    return subprocess.check_output(["gh", "api", api + path])

def assemble(group, pin):
    run = str(pin["run"])
    exact = pin["head"]
    meta = json.loads(get("runs/" + run))
    assert meta["head_sha"] == exact and meta["head_branch"] == "research/math-fleet/w382", (group, run)
    pages = json.loads(subprocess.check_output(["gh","api","--paginate","--slurp",api+"runs/"+run+"/artifacts?per_page=100"]))
    items = {item["name"]: item for page in pages for item in page["artifacts"] if not item["expired"]}
    for kind in pin["groups"]:
        name = pin["pattern"] + "-" + kind + "-" + run
        item = items[name]
        if item.get("workflow_run"):
            assert str(item["workflow_run"]["id"]) == run and item["workflow_run"]["head_sha"] == exact
        body = get(f"artifacts/{item['id']}/zip")
        digest = sha256(body).hexdigest()
        assert len(body) == item["size_in_bytes"] and item["digest"] == "sha256:" + digest
        with ZipFile(BytesIO(body)) as outer:
            assert len(outer.namelist()) == len(set(outer.namelist()))
            def entry(basename):
                paths = [p for p in outer.namelist() if Path(p).name == basename]
                assert len(paths) == 1, (name, basename, paths)
                return outer.read(paths[0])
            details = json.loads(entry("verified.json"))
            payload = entry("objects.zip")
        assert str(details["run"]) == run and details["commit"] == exact and details["compiler"] == VERSION
        assert details.get("kind", details.get("stage")) == kind and details["exit_status"] == 0
        for command in details["commands"]:
            assert command["exit_status"] == 0, (name,command)
        assert details["axioms"] and all(set(v) <= {"propext","Quot.sound","Classical.choice"} for v in details["axioms"].values())
        object_hash = sha256(payload).hexdigest()
        assert object_hash == details["objects_sha256"]
        tmp = OUT / "incoming.zip"
        tmp.write_bytes(payload)
        objects = restore(tmp,BUILD,{"run":run,"commit":exact,"compiler":VERSION,"kind":kind,"exit_status":0})
        tmp.unlink()
        assert objects["modules"] == details["modules"], name
        receipt["components"].append({"family":group,"kind":kind,"id":item["id"],"run":run,"commit":exact,
                                      "archive_sha256":digest,"objects_sha256":object_hash,"modules":len(objects["modules"])})
    root = pins["root_exports"][group]
    assert (BUILD / (root + ".olean")).is_file() and (BUILD / (root + ".lean")).is_file(), root

for family in ("prefix","route","bank","footprint"):
    assemble(family,pins["components"][family])
bridge = SUPPORT / pins["bridge_path"]
for source in (bridge, HERE / "PhysicalPopulation21Complete.lean"):
    shutil.copyfile(source, BUILD/source.name)
    stock.kernel(BUILD,source.stem)
audit = [("MixedBoardBridge","FourTermInterval.LeftZdd.balanced_total_bound"),
         ("PhysicalPopulation21Complete","Erdos142Interval90.PhysicalPopulation21.opposite"),
         ("PhysicalPopulation21Complete","Erdos142Interval90.PhysicalPopulation21.exact_twenty_one")]
receipt["axioms"] = stock.audit(BUILD,"AuditPhysicalPopulation21",audit)
mods = ["MixedBoardBridge","PhysicalPopulation21Complete"]
files = [p for m in mods for p in BUILD.glob(m + ".*") if p.name in {m + ".lean",m + ".olean"} or p.name.startswith(m + ".olean.")]
receipt["objects_sha256"] = pack(OUT/"objects.zip",files,{"commit":receipt["commit"],"run":receipt["run"],
    "kind":"population21","compiler":VERSION,"modules":mods,"exit_status":0})
receipt["exit_status"] = 0
(OUT/"verified.json").write_text(json.dumps(receipt,indent=2)+"\n",encoding="utf-8")
