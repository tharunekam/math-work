"""Audit the original native prime-band and square Ramsey run and retain its original ZIP on its worker."""
import base64
import hashlib
import io
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import zipfile

def gh(method, endpoint, data=None):
    args = ["gh", "api", "--method", method, endpoint]
    if data is not None:
        args.extend(["--input", "-"])
    return subprocess.check_output(args, input=None if data is None else json.dumps(data).encode())

def digest(value):
    return hashlib.sha256(value).hexdigest()

def git_blob(data):
    return hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()

def document(obj):
    return (json.dumps(obj, indent=2, sort_keys=True)+"\n").encode()

config=json.loads(Path(__file__).with_name("pins.json").read_bytes())
repo=config["repo"]
def api(method,suffix,payload=None):
    return json.loads(gh(method, "repos/"+repo+"/"+suffix, payload))

descriptor=api("GET","actions/artifacts/"+str(config["artifact"]))
job=api("GET","actions/jobs/"+str(config["job"]))
assert job["conclusion"]=="success" and job["run_id"]==config["run"]
assert descriptor["workflow_run"]["id"]==config["run"]
assert descriptor["workflow_run"]["head_sha"]==config["source_commit"]
assert descriptor["digest"]=="sha256:"+config["archive"] and descriptor["size_in_bytes"]==config["archive_bytes"]
archive=gh("GET","repos/"+repo+"/actions/artifacts/"+str(config["artifact"])+"/zip")
assert digest(archive)==config["archive"] and len(archive)==config["archive_bytes"]
with zipfile.ZipFile(io.BytesIO(archive)) as zin:
    assert zin.testzip() is None
    members={}
    for entry in zin.infolist():
        name=entry.filename
        if entry.is_dir():
            continue
        assert name not in members and not name.startswith("/") and "\\" not in name and ".." not in name.split("/")
        members[name]=zin.read(entry)
signed={}
for line in members["SHA256SUMS"].decode().splitlines():
    m=re.fullmatch(r"([0-9a-f]{64}) [ *](?:\./)?(.+)",line)
    assert m and m[2] not in signed
    signed[m[2]]=m[1]
assert set(signed)==set(members)-{"SHA256SUMS"}
for name, expected in signed.items():
    assert digest(members[name])==expected, name
core=json.loads(members["verification.json"])
sq=json.loads(members["square/verification.json"])
assert core["candidate_head"]==sq["source_commit"]==config["source_commit"]
assert core["mathlib_base"]==core["mathlib_base_expected"]==sq["mathlib"]==config["mathlib"]
assert core["formal_base"]==config["formal"] and core["research_base"]==config["research_base"]
assert core["compiler"]==sq["compiler"]==members["lean-version.txt"].decode().strip()
assert "4.33.1" in core["compiler"] and config["lean"] in core["compiler"]
allowed={"propext","Classical.choice","Quot.sound"}
def printed_axioms(log):
    names=re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",log.decode())
    result={}
    for name, text in names:
        axes=sorted(a.strip() for a in text.split(",") if a.strip())
        assert name not in result and set(axes)<=allowed, (name, axes)
        result[name]=axes
    return result
assert core["verification"]=="accepted" and len(core["order"])==65
assert set(core["direct_sources"])==set(config["core_oids"]) and len(config["core_oids"])==67
for name, item in core["direct_sources"].items():
    if "formal_sha256" in item:
        raw=members["sources/"+item["path"]]
        assert digest(raw)==item["formal_sha256"]
    else:
        raw=members["sources/"+name+".lean"]
        assert digest(raw)==item["staged_sha256"]==item["original_sha256"]
    assert git_blob(raw)==config["core_oids"][name], name
    assert re.fullmatch(r"[0-9a-f]{64}",item["object_sha256"])
for label,step in core["steps"].items():
    assert step["exit"]==0 and digest(members["logs/"+label+".txt"])==step["stdout_sha256"], label
main_axioms=printed_axioms(members["logs/Reimport.txt"])
assert set(main_axioms)==set(core["checked_theorems"]) and main_axioms==config["core_axioms"] and len(main_axioms)==21
assert sq["verification"]=="accepted" and sq["sources"]==config["square_sources"]
assert set(sq["sources"])==set(config["square_oids"])==set(sq["modules"]) and len(sq["modules"])==19
for label, step in sq["steps"].items():
    assert digest(members["square/"+label+".log"])==step["sha256"] and step["exit"]==0, label
square_axioms={}
for name,row in sq["sources"].items():
    raw=members["square/sources/"+name+".lean"]
    assert digest(raw)==row["sha256"] and git_blob(raw)==config["square_oids"][name],name
    assert sq["modules"][name]=="accepted" and sq["steps"][name]["exit"]==0
    assert sq["steps"]["fresh-"+name]["exit"]==0
    axes=printed_axioms(members["square/fresh-"+name+".log"])
    assert set(axes)==set(row["declarations"])
    square_axioms.update(axes)
assert square_axioms==sq["theorems"] and len(square_axioms)==11

import time

research, mathlib, receipt = map(lambda s: Path(s).resolve(), sys.argv[1:])
packet = Path(__file__).resolve().parent
receipt.mkdir(exist_ok=True, parents=True)
sources = receipt / "sources"
objects = receipt / "objects"
logs = receipt / "logs"
for folder in (sources, objects, logs):
    folder.mkdir(exist_ok=True)
(receipt / "original.zip").write_bytes(archive)
(receipt / "original-verification.json").write_bytes(members["verification.json"])
(receipt / "original-square-verification.json").write_bytes(members["square/verification.json"])
expected = json.loads((packet / "sources.json").read_text())
available = {}
for name, item in core["direct_sources"].items():
    available[name] = members["sources/" + (item["path"] if "formal_sha256" in item else name + ".lean")]
for name in sq["sources"]:
    available[name] = members["square/sources/" + name + ".lean"]
for name, row in expected.items():
    raw = (packet / (name + ".lean")).read_bytes()
    assert digest(raw) == row["sha256"], name
    available[name] = raw
imports = re.compile(r"^\s*(?:(?:public|private|meta)\s+)*import\s+([\w.]+)", re.M)
builtin = ("Init", "Lean", "Std", "Batteries", "Aesop", "Qq", "Plausible", "LeanSearchClient", "ImportGraph", "ProofWidgets")
cache = set()
archive_modules = set()
order = []
pending = set()
seen = set()
def collect(name):
    if name in seen:
        return
    if name == "Mathlib" or name.startswith("Mathlib."):
        cache.add(name)
        return
    if name.startswith("Archive."):
        archive_modules.add(name)
        return
    if name.split(".")[0] in builtin:
        return
    assert name in available, name
    assert name not in pending, "cyclic research imports"
    pending.add(name)
    for dep in imports.findall(available[name].decode()):
        collect(dep)
    pending.remove(name)
    seen.add(name)
    order.append(name)
for name in expected:
    collect(name)
for name in archive_modules:
    src = mathlib / (name.replace(".", "/") + ".lean")
    for dep in imports.findall(src.read_text()):
        if dep == "Mathlib" or dep.startswith("Mathlib."):
            cache.add(dep)
for name in order:
    path = sources / (name.replace(".", "/") + ".lean")
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(available[name])
report = {
    "verification": "incomplete",
    "source_commit": subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=research, text=True).strip(),
    "mathlib": subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=mathlib, text=True).strip(),
    "original_run": config["run"],
    "original_archive_sha256": digest(archive),
    "original_verified_members": len(signed),
    "source_order": order,
    "sources": {name: {"sha256": digest(available[name]), "git_blob": git_blob(available[name])} for name in order},
    "steps": {},
    "theorems": {},
}
assert report["mathlib"] == config["mathlib"]
def save():
    (receipt / "verification.json").write_bytes(document(report))
def command(label, args, cwd, env=None):
    start = time.monotonic()
    log = logs / (label + ".txt")
    try:
        result = subprocess.run(args, cwd=cwd, env=env, capture_output=True, timeout=2700)
        raw = result.stdout + result.stderr
        status = result.returncode
    except subprocess.TimeoutExpired as exc:
        raw = (exc.stdout or b"") + (exc.stderr or b"") + b"\nExplicit 2700 second timeout.\n"
        status = 124
    log.write_bytes(raw)
    report["steps"][label] = {"exit": status, "seconds": round(time.monotonic()-start, 3), "sha256": digest(raw), "command": args}
    save()
    if status or b"sorryAx" in raw or b"declaration uses 'sorry'" in raw:
        print(raw.decode(errors="replace"), flush=True)
        raise SystemExit(status or 1)
    return raw
save()
compiler = command("compiler", ["lean", "--version"], mathlib).decode().strip()
assert "version 4.33.1" in compiler and config["lean"] in compiler
report["compiler"] = compiler
command("cache", ["lake", "exe", "cache", "get", *(name.replace(".", "/") + ".lean" for name in sorted(cache))], mathlib)
for name in sorted(archive_modules):
    command("archive-" + name, ["lake", "build", name], mathlib)
native = subprocess.check_output(["elan", "which", "lean"], cwd=mathlib, text=True).strip()
lean_paths = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=mathlib, text=True).strip().split(os.pathsep)
env = {**os.environ, "LEAN_PATH": os.pathsep.join([str(objects), *[str((mathlib / p).resolve()) for p in lean_paths if p]])}
for name in order:
    src = Path(name.replace(".", "/") + ".lean")
    obj = objects / src.with_suffix(".olean")
    obj.parent.mkdir(parents=True, exist_ok=True)
    command(name, [native, "-j1", "-M5000", "-o", str(obj), str(src)], sources, env)
    report["sources"][name]["object_sha256"] = digest(obj.read_bytes())
    save()
    if name not in expected:
        continue
    declarations = expected[name]["declarations"]
    fresh = sources / ("Fresh" + name + ".lean")
    fresh.write_text("import " + name + "\n" + "".join("#check " + t + "\n#print axioms " + t + "\n" for t in declarations))
    printed = command("fresh-" + name, [native, "-j1", "-M5000", fresh.name], sources, env)
    actual = printed_axioms(printed)
    assert set(actual) == set(declarations), name
    report["theorems"].update(actual)
    save()
assert set(report["theorems"]) == {t for row in expected.values() for t in row["declarations"]}
report["verification"] = "accepted"
save()
print(json.dumps({"verification": report["verification"], "theorems": report["theorems"], "dependency_modules": len(order)-len(expected)}, indent=2), flush=True)
