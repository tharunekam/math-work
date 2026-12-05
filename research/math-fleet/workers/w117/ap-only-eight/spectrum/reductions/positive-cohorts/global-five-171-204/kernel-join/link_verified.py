"""Link the already checked five-red guard obligations, without recompiling numerical cuts."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import zipfile

repo, downloaded, output = (Path(p).resolve() for p in sys.argv[1:])
packet = repo/"research/math-fleet/workers/w117/ap-only-eight/spectrum/reductions/positive-cohorts/global-five-171-204/kernel-join"
manifest = json.loads((packet/"twenty-three-roots.json").read_bytes())
objects = output/"objects"
receipts = output/"receipt"
objects.mkdir(parents=True,exist_ok=True)
receipts.mkdir(parents=True,exist_ok=True)

def sha(b):
    return hashlib.sha256(b).hexdigest()

def copy_member_modules(path, expected, names):
    assert sha(path.read_bytes()) == expected
    with zipfile.ZipFile(path) as archive:
        for m in names:
            receipt = json.loads(archive.read(m+".json"))
            source = archive.read(m+".lean")
            obj = archive.read(m+".olean")
            assert receipt["exit"] == 0 and receipt["name"] == m
            assert "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in receipt["lean"]
            assert sha(source) == receipt["source_sha256"] and sha(obj) == receipt["object_sha256"]
            assert receipt["stdout"] == archive.read(m+".log").decode()
            target = objects/(m+".olean")
            if target.exists():
                assert sha(target.read_bytes()) == sha(obj)
            else:
                target.write_bytes(obj)

seen = {}
for i,lane in enumerate(manifest["lanes"]):
    run = downloaded/str(i)
    summary = json.loads((run/"complete.json").read_bytes())
    assert summary["lane"] == i
    assert [p["id"] for p in summary["records"]] == lane["ids"]
    for case in summary["records"]:
        index = case["id"]
        p = next(x for x in manifest["proofs"] if x["id"] == index)
        assert index not in seen and case["guard"] == p["guard"]
        assert case["ordinal_sha256"] == p["raw_sha256"]
        source = json.loads((run/"archives"/(str(index)+"-source.json")).read_bytes())
        assert source["id"] == "Five171Leaf"+str(index) and source["guard"]==p["guard"]
        assert source["source_sha256"] == p["raw_sha256"]
        assert len(source["modules"]) == case["modules"]
        start=0
        for batch in case["batches"]:
            expected = source["modules"][start:start+batch["count"]]
            copy_member_modules(run/"archives"/batch["file"], batch["sha256"], expected)
            start+=len(expected)
        assert start==len(source["modules"])
        seen[index] = {"ordinal_sha256":p["raw_sha256"],"modules":start,"model_theorem":case["final"]}
    if i==0:
        for path in (run/"engine").glob("*.olean"):
            shutil.copyfile(path,objects/path.name)
assert set(seen) == {x["id"] for x in manifest["proofs"]}
legacy = repo/manifest["existing_six"]["result"]
prior = json.loads(legacy.read_bytes())
assert prior["name"] == "SixRed" and prior["positive_dimacs"] == [171,204,230,249,255,262]
assert prior["checked_modules"] == 490 and prior["final_ordinary_receipt"]["exit"] == 0
oldbase = legacy.parent.parent
for part in prior["checkpoints"]:
    folder=oldbase/("part"+str(part["part"]))
    index=json.loads((folder/"index.json").read_bytes())
    assert index["zip_sha256"] == part["zip_sha256"]
    copy_member_modules(folder/"kernel.zip", part["zip_sha256"], index["modules"])
assert (objects/"W117ExactSixRedOriginal.olean").is_file()
for mod in ("FiveRed","AllFiveOriginal"):
    shutil.copyfile(packet/(mod+".lean"),receipts/(mod+".lean"))
env = dict(os.environ,LEAN_PATH=str(objects)+os.pathsep+os.environ["LEAN_PATH"])
compiler = repo/"research/math-fleet/workers/w117/ap-only-eight/compile_module.py"
subprocess.run([sys.executable,str(compiler),"FiveRed","AllFiveOriginal"],cwd=receipts,env=env,check=True)
top=json.loads((receipts/"AllFiveOriginal.json").read_bytes())
assert "'W117Five171.globalFive' depends on axioms:" in top["stdout"]
assert all(x.strip() in {"propext","Classical.choice","Quot.sound"} for x in top["stdout"].split("[")[-1].split("]")[0].split(","))
(receipts/"linked-source-inputs.json").write_text(json.dumps({"proofs":seen,"existing_six":manifest["existing_six"],"final":top},indent=2)+"\n")
