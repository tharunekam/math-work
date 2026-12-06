"""Replay the cutoff-139 certificate in four disjoint source families, then check the exact canonical theorem."""
from hashlib import sha1, sha256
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
WORKER = HERE.parents[1]
ROOT = Path.cwd().resolve()
OUT = ROOT / "proof"
SOURCE = ROOT / "generated"
PLAN = json.loads((HERE / "prefix-47650744205.json").read_bytes())
CHECKER = WORKER / "finite-next/check.py"
DRIVER = HERE.parent / "parallel-check.py"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
KERNEL = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"


def gitblob(data):
    return sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()


def digest(path):
    checksum = sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda:stream.read(1 << 20), b""):
            checksum.update(chunk)
    return checksum.hexdigest()


def read(path):
    return json.loads(path.read_bytes())


def save(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(data, indent=2)+"\n", encoding="utf-8", newline="\n")


def expected_sources():
    """Compare every input, all 1,296 retained compiler exits and all 104 original axiom reports."""
    index_path = HERE.parent / "receipts/lean-source-manifest.json"
    if (gitblob(index_path.read_bytes()) != PLAN["independent_source_manifest"]["blob"]
            or gitblob(CHECKER.read_bytes()) != PLAN["original_check_blob"]
            or gitblob(DRIVER.read_bytes()) != "7e0bc00b886bb35230d42436c130aa5319d73c39"):
        raise ValueError("kernel checker or source census differs")
    index = read(index_path)["rows"]
    meta = PLAN["original_artifact"]
    route = "repos/tharunekam/math-work/actions/artifacts/"+str(meta["id"])
    local_original = os.environ.get("W843_ORIGINAL_PREFIX_ZIP")
    local_meta = os.environ.get("W843_ORIGINAL_PREFIX_META")
    if bool(local_original) != bool(local_meta):
        raise ValueError("local verification requires both original ZIP and metadata")
    original = (read(Path(local_meta)) if local_meta
                else json.loads(subprocess.check_output(["gh","api",route])))
    if (original["workflow_run"]["id"] != PLAN["run"] or original["workflow_run"]["head_sha"] != PLAN["source"]
            or original["digest"] != meta["digest"] or original["size_in_bytes"] != meta["bytes"]):
        raise ValueError("original Actions artifact identity differs")
    raw = Path(local_original).read_bytes() if local_original else subprocess.check_output(["gh","api",route+"/zip"])
    if len(raw) != meta["bytes"] or "sha256:"+sha256(raw).hexdigest() != meta["digest"]:
        raise ValueError("original complete ZIP differs")
    SOURCE.mkdir()
    with ZipFile(BytesIO(raw)) as z:
        if z.testzip() is not None:
            raise ValueError("invalid CRC in original ZIP")
        names = [row["module"] for row in index]
        if (len(names) != 1500 or len(set(names)) != 1500
                or z.read("sources/modules.txt").decode().splitlines() != names):
            raise ValueError("original module sequence differs")
        contract = json.loads(z.read("contract.json"))
        if contract != json.loads(z.read("sources/declarations.json")) or sum(map(len,contract.values())) != 118:
            raise ValueError("original declaration contract differs")
        for row in index:
            name = row["module"]
            data = z.read("sources/"+name+".lean")
            if not name.isidentifier() or len(data) != row["bytes"] or sha256(data).hexdigest() != row["sha256"]:
                raise ValueError("generated input differs for "+name)
            (SOURCE/(name+".lean")).write_bytes(data)
        previous = json.loads(z.read("commands.json"))
        known = {r["name"]:set(r["axioms"]) for r in PLAN["axiom_reports"]}
        found = {}
        for row, spec in zip(previous,index):
            name = row["module"]
            if row["exit"] != 0 or name != spec["module"] or row["source_sha256"] != spec["sha256"]:
                raise ValueError("previous validation differs for "+name)
            if "-DwarningAsError=true" not in row["command"] or set(row["axioms"]) != set(contract.get(name,[])):
                raise ValueError("original strict declaration contract differs for "+name)
            for theorem, ax in row["axioms"].items():
                if set(ax)-ALLOWED or theorem in found:
                    raise ValueError("original axiom report differs")
                found[theorem] = set(ax)
        if len(previous) != PLAN["accepted_prefix"] or previous[-1]["module"] != PLAN["last_completed"] or found != known:
            raise ValueError("incomplete original prefix")
    save(OUT/"original-prefix.json", {"original":meta,"original_modules":len(previous),"axiom_reports":len(found),
         "verified_sources":len(index),"source_manifest":PLAN["independent_source_manifest"]})
    return index,contract


def selection(index, part):
    classes = set(PLAN["shards"][part]["classes"])
    shared = set(PLAN["shared"] if part==0 else ["Spec139","WeightedCover"])
    return [r for r in index if r["module"] in shared or (r["module"].startswith("Kernel139P")
            and r["module"][10:13] in classes)]


def project(rows, contract):
    subset = ROOT/"subset"
    subset.mkdir()
    names = [r["module"] for r in rows]
    for name in names:
        os.link(SOURCE/(name+".lean"), subset/(name+".lean"))
    (subset/"modules.txt").write_text("\n".join(names)+"\n",encoding="utf-8",newline="\n")
    body = {name:contract[name] for name in names if name in contract}
    save(subset/"declarations.json",body)
    return subset


def verify_module(row, src, contract, obj):
    name = src["module"]
    if (row["module"]!=name or row["exit"]!=0 or row["source_sha256"]!=src["sha256"]
            or "-DwarningAsError=true" not in row["command"] or digest(obj)!=row["olean_sha256"]
            or set(row["axioms"])!=set(contract.get(name,[]))
            or any(set(ax)-ALLOWED for ax in row["axioms"].values())):
        raise ValueError("kernel receipt differs for "+name)


def part_run(part):
    index,contract=expected_sources()
    rows=selection(index,part)
    need=PLAN["shards"][part]["original_modules"] + (len(PLAN["shared"]) if part==0 else 2)
    if len(rows)!=need:
        raise ValueError("incomplete phase allocation")
    names={r["module"] for r in rows}
    all_local={r["module"] for r in index}
    for row in rows:
        if (set(row["imports"]) & all_local)-names:
            raise ValueError("phase is not closed under local imports")
    subset=project(rows,contract)
    objects=OUT/"objects"
    results=OUT/"receipts"
    cmd=[sys.executable,"-I",str(DRIVER),str(subset),str(objects),str(results),
         str(subset/"declarations.json"),str(CHECKER)]
    subprocess.run(cmd,check=True)
    records=read(results/"commands.json")
    if len(records)!=len(rows):
        raise ValueError("incomplete fresh phase")
    for record,row in zip(records,rows,strict=True):
        verify_module(record,row,contract,objects/(row["module"]+".olean"))
    files={path.name:digest(path) for path in objects.iterdir() if path.is_file()}
    save(OUT/"phase.json",{"part":part,"worker":os.environ["GITHUB_SHA"],"run":os.environ["GITHUB_RUN_ID"],
         "lean":subprocess.check_output(["lean","--version"],text=True).strip(),"classes":PLAN["shards"][part]["classes"],
         "modules":len(records),"files":files,"command":cmd})
    print(json.dumps({"part":part,"modules":len(records),"original_leaves":PLAN["shards"][part]["leaf_count"]}),flush=True)


def join():
    index,contract=expected_sources()
    table={r["module"]:r for r in index}
    out=OUT/"objects"
    out.mkdir()
    records={}
    for part in range(4):
        directory=ROOT/"parts"/str(part)
        meta=read(directory/"phase.json")
        expected=selection(index,part)
        if (meta["part"]!=part or meta["worker"]!=os.environ["GITHUB_SHA"] or meta["run"]!=os.environ["GITHUB_RUN_ID"]
                or KERNEL not in meta["lean"] or meta["classes"]!=PLAN["shards"][part]["classes"]):
            raise ValueError("unexpected phase identity")
        actual=read(directory/"receipts/commands.json")
        if len(actual)!=len(expected) or meta["modules"]!=len(expected):
            raise ValueError("incomplete phase export")
        for name,expected_hash in meta["files"].items():
            original=directory/"objects"/name
            if Path(name).name!=name or digest(original)!=expected_hash:
                raise ValueError("phase object bytes differ: "+name)
            target=out/name
            if target.exists():
                if digest(target)!=expected_hash:
                    raise ValueError("overlapping original objects have different bytes: "+name)
            else:
                os.link(original,target)
        for receipt,row in zip(actual,expected,strict=True):
            name=row["module"]
            verify_module(receipt,row,contract,out/(name+".olean"))
            if name in records and records[name]["olean_sha256"]!=receipt["olean_sha256"]:
                raise ValueError("incompatible shared module "+name)
            records[name]=receipt
    remaining=PLAN["join"]
    if set(table)-set(records)!=set(remaining) or len(records)!=1498:
        raise ValueError("incomplete recovered object graph")
    subset=project([table[n] for n in remaining],contract)
    receipts=OUT/"final"
    cmd=[sys.executable,"-I",str(CHECKER),str(subset),str(out),str(receipts),str(subset/"declarations.json")]
    subprocess.run(cmd,check=True)
    for row in read(receipts/"commands.json"):
        name=row["module"]
        verify_module(row,table[name],contract,out/(name+".olean"))
        records[name]=row
    axioms={th:values for row in records.values() for th,values in row["axioms"].items()}
    if set(records)!=set(table) or len(axioms)!=118 or PLAN["endpoint"] not in axioms:
        raise ValueError("final theorem coverage differs")
    save(OUT/"complete.json",{"worker":os.environ["GITHUB_SHA"],"run":os.environ["GITHUB_RUN_ID"],"exit":0,
         "kernel":subprocess.check_output(["lean","--version"],text=True).strip(),"modules":len(records),
         "declarations":axioms,"objects":{name:row["olean_sha256"] for name,row in records.items()},
         "original":PLAN["original_artifact"],"final_command":cmd})
    print(json.dumps({"canonical":PLAN["endpoint"],"accepted":len(axioms),"checked_modules":len(records)}),flush=True)


if __name__=="__main__":
    if KERNEL not in subprocess.check_output(["lean","--version"],text=True):
        raise ValueError("wrong Lean kernel")
    if sys.argv[1:] == ["join"]:
        join()
    elif len(sys.argv)==2 and sys.argv[1] in ("0","1","2","3"):
        part_run(int(sys.argv[1]))
    else:
        raise ValueError("choose one of the four source families or the final join")
