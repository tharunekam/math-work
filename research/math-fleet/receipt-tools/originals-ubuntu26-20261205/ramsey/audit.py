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
    assert method == "GET" and data is None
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
OUTPUT=Path(sys.argv[1]).resolve()
OUTPUT.mkdir(parents=True,exist_ok=True)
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

(OUTPUT/"original.zip").write_bytes(archive)
(OUTPUT/"original-artifact-metadata.json").write_bytes(document(descriptor))
(OUTPUT/"original-job-metadata.json").write_bytes(document(job))
run=api("GET","actions/runs/"+str(config["run"]))
assert run["head_sha"]==config["source_commit"] and run["conclusion"]=="success" and run["run_attempt"]==1
(OUTPUT/"original-run-metadata.json").write_bytes(document(run))
print("BEGIN ORIGINAL ZIP BASE64 w103-ramsey "+digest(archive),flush=True)
encoded=base64.b64encode(archive).decode()
for start in range(0,len(encoded),4000):
    print(encoded[start:start+4000],flush=True)
print("END ORIGINAL ZIP BASE64 w103-ramsey",flush=True)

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

for name,data in members.items():
    target=OUTPUT/"extracted"/name
    target.parent.mkdir(parents=True,exist_ok=True)
    target.write_bytes(data)
    if name.endswith(".log") or name.startswith("logs/") or name in ("verification.json","square/verification.json","lean-version.txt"):
        print("BEGIN ORIGINAL FILE w103-ramsey "+name+" "+digest(data),flush=True)
        print(data.decode("utf-8"),end="",flush=True)
        print("\nEND ORIGINAL FILE",flush=True)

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
summary={"run":config["run"],"job":config["job"],"artifact":config["artifact"],"archive_sha256":digest(archive),
    "archive_bytes":len(archive),"verified_manifest_members":len(signed),"source_commit":config["source_commit"],
    "mathlib":config["mathlib"],"formal":config["formal"],"compiler":core["compiler"],
    "main_source_count":67,"main_source_modules":65,"formal_prerequisites":2,"square_source_modules":19,
    "main_source_git_oids":config["core_oids"],"square_source_git_oids":config["square_oids"],
    "main_accepted":main_axioms,"square_accepted":square_axioms,"total_accepted_names":len(set(main_axioms)|set(square_axioms)),
    "scope":"Native graphRamsey prime-band inequalities, exact prime-square star values, and the classical Parsons upper bound."}
outputs={"original.zip":archive,"independent-audit.json":document(summary),"verification.json":members["verification.json"],
        "square-verification.json":members["square/verification.json"],"SHA256SUMS":members["SHA256SUMS"]}
print(json.dumps({k:v for k,v in summary.items() if k not in ("main_source_git_oids","square_source_git_oids","main_accepted","square_accepted")},indent=2),flush=True)

for name,data in outputs.items():
    (OUTPUT/name).write_bytes(data)
console=gh("GET","repos/"+repo+"/actions/jobs/"+str(config["job"])+"/logs")
(OUTPUT/"original-job.log").write_bytes(console)
print("ORIGINAL NATIVE AUDIT PASSED w103-ramsey",flush=True)
