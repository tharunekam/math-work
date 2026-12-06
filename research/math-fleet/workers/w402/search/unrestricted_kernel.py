"""Verify the original unrestricted bounded-graph certificate in ordinary Lean processes."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import gzip
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tarfile
import zipfile

from render_blocks import JOIN
from shard_replay import generate
from run_native_nine import run_command, write_json
from run_packed_benchmark import axiom_audit


def sha(data):
    return hashlib.sha256(data).hexdigest()


def checkout(directory):
    return subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=directory).decode().strip()


def projection_count(rows, cap):
    reachable = {len(rows)-1}
    for index in range(len(rows)-1, -1, -1):
        if index not in reachable:
            continue
        order, _, pivot, seen, actions = rows[index]
        if order > cap:
            raise ValueError("a lower-bound projection exceeded its cap")
        for point in range(order + int(order < cap)):
            if point < order and (point == pivot or point in seen):
                continue
            action = actions[point]
            if isinstance(action, list):
                continue
            child = action if isinstance(action, int) else action["row"]
            if not 0 <= child < index:
                raise ValueError("invalid projection edge")
            reachable.add(child)
    return len(reachable)


def dispatch(first, last, width, stem):
    if last-first == 1:
        return stem + str(first) + " i"
    mid = (first+last)//2
    return ("(if i < " + str(mid*width) + " then " + dispatch(first,mid,width,stem) +
            " else " + dispatch(mid,last,width,stem) + ")")


def regional_database(data, groups, width, bound):
    group_width = 32
    regions = []
    ns = "W402.Shard" + str(bound)
    for first in range(0,len(groups),group_width):
        last = min(first+group_width,len(groups))
        slot = len(regions)
        name = f"W402Region{slot:03d}"
        imports = "".join("import " + n + "\n" for n in groups[first:last])
        body = (f"def region{slot} (i : ℕ) : SearchRow :=\n  " +
                dispatch(first,last,width,"lookupGroup"))
        (data / (name+".lean")).write_bytes((imports + "\nnamespace " + ns + "\n\n" + body +
                                             "\n\nend " + ns + "\n").encode())
        regions.append(name)
    body = ("def db (i : ℕ) : SearchRow :=\n  " +
            dispatch(0,len(regions),group_width*width,"region") + "\n\n" +
            JOIN.replace("private theorem","theorem"))
    imports = "".join("import " + n + "\n" for n in regions)
    (data / "W402ShardDB.lean").write_bytes((imports + "\nnamespace " + ns + "\n\n" + body +
                                             "\n\nend " + ns + "\n").encode())
    return regions


def fetch_original(manifest, work):
    archive = work / "original.zip"
    endpoint = "repos/tharunekam/math-work/actions/artifacts/" + str(manifest["input_artifact"]) + "/zip"
    with archive.open("wb") as out:
        subprocess.run(["gh","api",endpoint],stdout=out,check=True,timeout=180)
    if sha(archive.read_bytes()) != manifest["input_archive_sha256"]:
        raise ValueError("original certificate ZIP SHA-256 mismatch")
    with zipfile.ZipFile(archive) as container:
        status = json.loads(container.read("status.json"))
        if not status["complete"] or status["rows"] != manifest["rows"] or status["bound"] != manifest["bound"]:
            raise ValueError("incomplete original graph census")
        packed = container.read("certificate.json.gz")
    raw = gzip.decompress(packed)
    rows = json.loads(raw)
    if len(rows) != manifest["rows"]:
        raise ValueError("original certificate row count differs")
    provenance = {"archive_sha256": manifest["input_archive_sha256"], "rows_sha256": sha(raw),
                  "original_status": status,
                  "reachable_by_cap": {b: projection_count(rows,b) for b in range(14,22)}}
    if provenance["reachable_by_cap"][21] != len(rows):
        raise ValueError("unused rows in original complete certificate")
    return rows, provenance


def generate_inputs(worker, canonical, work, data, out, manifest):
    if sha((worker/"search/shard_replay.py").read_bytes()) != manifest["generator_sha256"]:
        raise ValueError("original order-fifteen generator changed")
    if checkout(canonical) != manifest["canonical"]:
        raise ValueError("unexpected canonical tree")
    parent = (canonical / manifest["parent"]).read_bytes()
    blob = hashlib.sha1(b"blob " + str(len(parent)).encode() + b"\0" + parent).hexdigest()
    if blob != manifest["parent_blob"]:
        raise ValueError("canonical parent object changed")
    stated = parent.decode().split("def H1 : Prop :=\n")[1].split("\n\n")[0]
    final = (worker / "unrestricted/W402Unrestricted.lean").read_bytes()
    if (sha(stated.encode()) != manifest["expected_type_sha256"] or sha(final) != manifest["final_source_sha256"] or
            ("theorem bounded_two_defects :\n" + stated + " := by\n").encode() not in final):
        raise ValueError("registered quantified statement differs")
    (data / "W402Unrestricted.lean").write_bytes(final)
    rows, provenance = fetch_original(manifest, work)
    bound, width = manifest["bound"], manifest["width"]
    stages = generate(rows, bound, data, width)
    if stages[1] != ["W402ShardDB"] or stages[3] != ["W402ShardFinal"]:
        raise ValueError("unexpected original dependency stages")
    regions = regional_database(data, stages[0], width, bound)
    for entry in manifest["helper_sources"]:
        raw = (worker / "lean" / (entry["module"]+".lean")).read_bytes()
        if sha(raw) != entry["sha256"]:
            raise ValueError("helper differs: " + entry["module"])
        (data / (entry["module"]+".lean")).write_bytes(raw)
    order = {"base":[e["module"] for e in manifest["helper_sources"]], "data":stages[0],
             "regions":regions, "db":stages[1], "proofs":stages[2], "final":stages[3]+["W402Unrestricted"]}
    provenance.update(width=width,groups=len(stages[0]),regions=len(regions),worker=checkout(worker))
    write_json(data/"layout.json",order)
    write_json(data/"provenance.json",provenance)
    write_json(out/"provenance.json",provenance)
    print("W402_UNRESTRICTED_CENSUS " + json.dumps(provenance,sort_keys=True),flush=True)
    return order


def environment(worker, mathlib, work, data, out, manifest, layout):
    env = dict(os.environ)
    version = subprocess.check_output(["lean","--version"],cwd=mathlib,env=env).decode().strip()
    if "4.33.1," not in version or manifest["compiler"] not in version or checkout(mathlib) != manifest["mathlib"]:
        raise ValueError("unexpected Lean or Mathlib")
    imports = set()
    for name in layout["base"]:
        src = (data / (name+".lean")).read_bytes().decode()
        imports.update(re.findall(r"^import (Mathlib\.\S+)$",src,re.M))
    if not imports:
        raise ValueError("missing graph prerequisites")
    if run_command(["lake","exe","cache","get",*sorted(imports)],mathlib,out/"cache.log",1800,env):
        raise ValueError("Mathlib cache failed")
    path = subprocess.check_output(["lake","env","python3","-c","import os;print(os.environ['LEAN_PATH'])"],
                                  cwd=mathlib,env=env).decode().strip()
    env["LEAN_PATH"] = str(data) + os.pathsep + path
    ctx = {"worker":checkout(worker),"canonical":manifest["canonical"],"target_blob":manifest["parent_blob"],
           "compiler":version,"mathlib":checkout(mathlib),"rows":manifest["rows"]}
    write_json(out/"context.json",ctx)
    return env


SUFFIXES = (".olean",".olean.private",".olean.server",".ir",".ilean")


def compile_stages(stages, data, out, env):
    results = []
    def one(name):
        log = out / (name+".log")
        src = data / (name+".lean")
        code = run_command(["lean","-j1","-o",name+".olean",src.name],data,log,2100,env)
        record = {"module":name,"exit":code,"source_sha256":sha(src.read_bytes()),"accepted":False,
                  "command":json.loads(log.with_suffix(".command.json").read_bytes())}
        if not code:
            output = log.read_bytes().decode("utf-8",errors="replace")
            if re.search(r"(?im)^.*?warning:",output):
                record["error"] = "unexpected Lean warning"
            else:
                decls = ["W402.Unrestricted.bounded_two_defects"] if name=="W402Unrestricted" else []
                record["axioms"] = {key:axiom_audit(output,key) for key in decls}
                record["objects"] = {name+s:sha((data/(name+s)).read_bytes()) for s in SUFFIXES
                                     if (data/(name+s)).is_file()}
                record["accepted"] = name+".olean" in record["objects"]
        write_json(log.with_suffix(".receipt.json"),record)
        if not record["accepted"]:
            print("W402_UNRESTRICTED_DIAGNOSTIC " + json.dumps(record,sort_keys=True),flush=True)
        return record
    with ThreadPoolExecutor(max_workers=min(3,os.cpu_count() or 1)) as pool:
        for stage in stages:
            done = list(pool.map(one,stage))
            results.extend(done)
            if not all(x["accepted"] for x in done):
                raise ValueError("a bounded-graph module did not pass")
            print("W402_UNRESTRICTED_STAGE " + json.dumps({"modules":len(stage),"first":stage[0],"last":stage[-1]}),flush=True)
    return results


def package(target, data, names):
    with tarfile.open(target,"w:gz",compresslevel=4) as tar:
        for name in sorted(set(names)):
            tar.add(data/name,arcname=name,recursive=False)


def unpack(target, data):
    with tarfile.open(target,"r:gz") as tar:
        for member in tar:
            name = member.name
            if not member.isfile() or Path(name).name != name or name in (".",".."):
                raise ValueError("unexpected archive member")
            content = tar.extractfile(member).read()
            destination = data/name
            if destination.exists() and destination.read_bytes() != content:
                raise ValueError("conflicting immutable module file: " + name)
            destination.write_bytes(content)


def verify(records, data, expected):
    if {r["module"] for r in records} != set(expected) or len(records) != len(expected):
        raise ValueError("incomplete or duplicated module coverage")
    for r in records:
        if not r["accepted"] or r["exit"] or r["command"]["exit"] or sha((data/(r["module"]+".lean")).read_bytes()) != r["source_sha256"]:
            raise ValueError("receipt/source mismatch")
        for name, checksum in r["objects"].items():
            if sha((data/name).read_bytes()) != checksum:
                raise ValueError("kernel object digest mismatch: " + name)


def main(worker, canonical, mathlib, work, mode, lane):
    manifest = json.loads((worker/"checker/unrestricted-kernel.json").read_bytes())
    data, out = work/"data", work/"receipts"
    data.mkdir(parents=True,exist_ok=True)
    out.mkdir(exist_ok=True)
    if mode == "prepare":
        layout = generate_inputs(worker,canonical,work,data,out,manifest)
    else:
        unpack(work/"inputs.tar.gz",data)
        layout = json.loads((data/"layout.json").read_bytes())
        if json.loads((data/"provenance.json").read_bytes())["worker"] != checkout(worker):
            raise ValueError("input packet comes from a different worker revision")
        common = layout["base"] + layout["data"] + layout["regions"] + layout["db"]
        verify(json.loads((data/"base-receipts.json").read_bytes()),data,common)
    env = environment(worker,mathlib,work,data,out,manifest,layout)
    if mode=="prepare":
        stages = [[n] for n in layout["base"]] + [layout[k] for k in ("data","regions","db")]
        records = compile_stages(stages,data,out,env)
        write_json(data/"base-receipts.json",records)
        names = [p.name for p in data.iterdir() if p.is_file()]
        package(work/"inputs.tar.gz",data,names)
        return
    if mode=="lane":
        selected = layout["proofs"][lane::manifest["lanes"]]
        records = compile_stages([selected],data,out,env)
        name = f"lane-{lane}-receipts.json"
        write_json(data/name,records)
        package(work/f"lane-{lane}.tar.gz",data,[name]+[f for r in records for f in r["objects"]])
        return
    for k in range(manifest["lanes"]):
        unpack(work/f"lane-{k}.tar.gz",data)
        records = json.loads((data/f"lane-{k}-receipts.json").read_bytes())
        verify(records,data,layout["proofs"][k::manifest["lanes"]])
    records = compile_stages([[n] for n in layout["final"]],data,out,env)
    write_json(out/"final.json",records)
    print("W402_UNRESTRICTED_FINAL " + json.dumps(records[-1],sort_keys=True),flush=True)


if __name__ == "__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for name in ("worker","canonical","mathlib","work"):
        p.add_argument(name,type=Path)
    p.add_argument("mode",choices=("prepare","lane","finish"))
    p.add_argument("--lane",type=int,default=0,choices=range(8))
    a=p.parse_args()
    main(a.worker.resolve(),a.canonical.resolve(),a.mathlib.resolve(),a.work.resolve(),a.mode,a.lane)
