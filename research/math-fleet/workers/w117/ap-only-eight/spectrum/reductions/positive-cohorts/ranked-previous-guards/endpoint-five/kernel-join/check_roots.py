"""Compile the eighty-eight new signed roots used by the W117 five-red composition."""
import gzip
import hashlib
import io
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile
import zipfile

repo, output = (Path(x).resolve() for x in sys.argv[1:3])
lane = int(sys.argv[3])
base = repo / "research/math-fleet/workers/w117/ap-only-eight"
reduce = base / "spectrum/reductions"
packet = reduce / "positive-cohorts/ranked-previous-guards/endpoint-five/kernel-join"
manifest = json.loads((packet / "eighty-eight-roots.json").read_bytes())
sys.path.insert(0, str(reduce / "lean/exact87"))
from generate import generate

def digest(b):
    return hashlib.sha256(b).hexdigest()

def checked(path, modules, env):
    subprocess.run([sys.executable, str(base/"compile_module.py"), *modules], cwd=path, env=env, check=True)

archived = repo / "research/math-fleet/workers/w117/chunk-verification/verified/linked-eight/original"
engine, bundles = output/"engine", output/"archives"
engine.mkdir(parents=True, exist_ok=True)
bundles.mkdir(parents=True, exist_ok=True)
with zipfile.ZipFile(archived/"eight.zip") as z:
    assert digest((archived/"eight.zip").read_bytes()) == "c1af887febfca8d32cc60ca603e06960e08c4feb303a0950d6fef28f45faa755"
    for m in ("KernelBridge.olean","OriginalBridge.olean"):
        (engine/m).write_bytes(z.read("formal/"+m))
    with tarfile.open(fileobj=io.BytesIO(z.read("evidence/link-evidence/linked-cut-objects.tar.xz")), mode="r:xz") as t:
        (engine/"PureCut.olean").write_bytes(t.extractfile("PureCut.olean").read())
with zipfile.ZipFile(archived/"signed.zip") as z:
    assert digest((archived/"signed.zip").read_bytes()) == "782a1589756b39f84fa651c63e19d1b29a3ac86974e59ffec22c59eae4ceab1d"
    (engine/"SignedOfCut.olean").write_bytes(z.read("SignedOfCut.olean"))
for m in ("SignedReplay","SignedOriginal"):
    shutil.copyfile(reduce/"lean"/(m+".lean"),engine/(m+".lean"))
env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(engine), os.environ.get("LEAN_PATH","")]))
checked(engine, ["SignedReplay","SignedOriginal"], env)
if lane == 0:
    shutil.copyfile(packet/"FiveRed191.lean",engine/"FiveRed191.lean")
    checked(engine, ["FiveRed191"], env)
entries = {x["id"]: x for x in manifest["proofs"]}
done = []
for index in manifest["lanes"][lane]["ids"]:
    p = entries[index]
    if "provider_archive" in p:
        spec=p["provider_archive"]
        outer=output/(str(spec["id"])+".zip")
        if not outer.exists():
            endpoint="/repos/tharunekam/math-work/actions/artifacts/"+str(spec["id"])+"/zip"
            with outer.open("wb") as sink:
                subprocess.run(["gh","api",endpoint],stdout=sink,check=True)
        assert outer.stat().st_size==spec["size"] and digest(outer.read_bytes())==spec["sha256"]
        with zipfile.ZipFile(outer) as stored:
            packed=stored.read(spec["file"])
        assert digest(packed)==spec["file_sha256"]
        with zipfile.ZipFile(io.BytesIO(packed)) as nested:
            raw=nested.read(spec["member"])
    elif "archive" in p:
        spec = p["archive"]
        body = (repo/spec["path"]).read_bytes()
        assert digest(body) == spec["sha256"]
        with zipfile.ZipFile(io.BytesIO(body)) as z:
            raw = gzip.decompress(z.read(spec["member"]))
    else:
        parts = []
        for spec in p["parts"]:
            part = (repo/spec["file"]).read_bytes()
            assert len(part) == spec["bytes"] and digest(part) == spec["sha256"]
            parts.append(part)
        raw = b"".join(parts)
    assert digest(raw) == p["raw_sha256"] and len(raw) == 2*p["check"]["nodes"]
    key = "Five191Leaf"+str(index)
    folder = output/str(index)
    folder.mkdir(exist_ok=True)
    proof = dict(id=key, guard=p["guard"], checked=p["check"], raw_sha256=p["raw_sha256"], formula_sha256=manifest["source_sha256"])
    result = generate(key, proof, raw, folder)
    assert result["source_sha256"] == p["raw_sha256"]
    assert result["independently_checked_nodes"] == p["check"]["nodes"]
    assert result["independently_checked_conflicts"] == p["check"]["conflicts"]
    (bundles/(str(index)+"-source.json")).write_text(json.dumps(result,indent=2)+"\n")
    batches = []
    for i in range(0,len(result["modules"]),24):
        group = result["modules"][i:i+24]
        checked(folder, group, env)
        archive = bundles / f"{index}-{i//24:03}.zip"
        with zipfile.ZipFile(archive,"w",zipfile.ZIP_DEFLATED) as z:
            for m in group:
                receipt = json.loads((folder/(m+".json")).read_bytes())
                assert receipt["exit"] == 0 and receipt["source_head"] == env["GITHUB_SHA"]
                assert receipt["run_id"] == env["GITHUB_RUN_ID"]
                assert receipt["source_sha256"] == result["source_files"][m] == digest((folder/(m+".lean")).read_bytes())
                assert receipt["object_sha256"] == digest((folder/(m+".olean")).read_bytes())
                assert receipt["stdout"] == (folder/(m+".log")).read_text()
                for extension in ("lean","olean","json","log"):
                    z.write(folder/(m+"."+extension), m+"."+extension)
        batches.append(dict(file=archive.name,sha256=digest(archive.read_bytes()),count=len(group)))
        print("verified",index,i,len(group),batches[-1]["sha256"],flush=True)
    last = result["modules"][-1]
    final = json.loads((folder/(last+".json")).read_bytes())
    assert f"'W117ExactGuard{key}.original' depends on axioms:" in final["stdout"]
    assert all(x.strip() in {"propext","Classical.choice","Quot.sound"} for x in final["stdout"].split("[")[-1].split("]")[0].split(","))
    item=dict(id=index,guard=p["guard"],replayed_words=p["check"]["nodes"],ordinal_sha256=p["raw_sha256"],modules=len(result["modules"]),batches=batches,final=final)
    (bundles/(str(index)+"-complete.json")).write_text(json.dumps(item,indent=2)+"\n")
    done.append(item)
assert [x["id"] for x in done] == manifest["lanes"][lane]["ids"]
(output/"complete.json").write_text(json.dumps(dict(lane=lane,records=done),indent=2)+"\n")
