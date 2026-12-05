"""Audit the original 29-module Lean run and retain its original ZIP on its worker."""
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
    m=re.fullmatch(r"([0-9a-f]{64}) [ *]\./(.+)",line)
    assert m and m[2] not in signed
    signed[m[2]]=m[1]
assert set(signed)==set(members)-{"SHA256SUMS"}
for name, expected in signed.items():
    assert digest(members[name])==expected, name
manifest_data=members["sources.json"]
assert git_blob(manifest_data)==config["source_manifest_blob"]
manifest=json.loads(manifest_data)
proof=json.loads(members["verification.json"])
assert proof["source_commit"]==config["source_commit"] and proof["source_manifest"]==manifest
assert proof["mathlib"]==config["mathlib"] and config["lean"] in proof["compiler"] and "4.33.1" in proof["compiler"]
assert proof["verdict"]=="accepted" and proof["failed"]==[]
assert set(manifest)==set(config["pins"]) and len(manifest)==29
assert set(proof["compiled_modules"])==set(manifest) and all(proof["module_verdicts"][m]=="accepted" for m in manifest)
assert members["lean-toolchain"].decode().strip()=="leanprover/lean4:v4.33.1"
decls=[]
for module, row in manifest.items():
    data=members["sources/"+module+".lean"]
    pin=config["pins"][module]
    assert digest(data)==pin["sha256"]==row["sha256"] and len(data)==pin["bytes"] and git_blob(data)==pin["git_blob"], module
    decls.extend(row["declarations"])
steps=proof["steps"]
for label in [*manifest,"fresh"]:
    assert steps[label]["exit"]==0 and steps[label]["stdout_sha256"]==digest(members[label+".log"]), label
assert len(decls)==len(set(decls))==78 and set(decls)==set(proof["declarations"])
written_probe="".join("import "+m+"\n" for m in manifest)+"".join("#check "+n+"\n#print axioms "+n+"\n" for n in decls)
assert members["Fresh.lean"]==written_probe.encode()
fresh=members["fresh.log"].decode()
patterns=re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",fresh,re.M)
assert len(patterns)==len(decls)
actual=dict((s, sorted(h.split(", ")) if h else []) for s,h in patterns)
assert actual==proof["declarations"] and all(set(ax)<={"propext","Classical.choice","Quot.sound"} for ax in actual.values())
assert not any(b"sorryAx" in members[m] or b"declaration uses 'sorry'" in members[m] for m in [*(mod+".log" for mod in manifest),"fresh.log"])
enumeration=json.loads(members["enumeration.json"])
assert len(enumeration["cases"])==17
for case in enumeration["cases"]:
    q,t,k=case["ring_order"],case["classes"],case["degree"]
    vertices=[tuple(v) for v in case["four_cycle"]]
    assert len(vertices)==len(set(vertices))==4
    mul,shift=case["label"]["multiplier"],case["label"]["shift"]
    for (i,u),(j,v) in zip(vertices,vertices[1:]+vertices[:1]):
        assert 0<=i<t and 0<=u<q
        assert 0<min((i-j)%t,(j-i)%t)<=k//2
        assert (u+v-(mul*i+shift)*(mul*j+shift))%q==0
audit={"run":config["run"],"job":config["job"],"artifact":config["artifact"],"archive_sha256":digest(archive),"archive_bytes":len(archive),"sha256_manifest_members":len(signed),"source_commit":config["source_commit"],"source_manifest_git_blob":config["source_manifest_blob"],"source_bytes":sum(x["bytes"] for x in config["pins"].values()),"module_count":len(manifest),"fresh_declaration_count":len(actual),"accepted_declarations":actual,"enumeration":{"verified_explicit_four_cycles":len(enumeration["cases"]),"factorizations_tested":enumeration["factorizations_tested"],"half_cases":enumeration["half_cases"],"orientations_tested":enumeration["orientations_tested"]},"compiler":proof["compiler"],"mathlib":proof["mathlib"],"research_scope":"Restriction on finite commutative nonfield multiplication-table graph lifts; no registered Ramsey leaf discharge."}
outputs={"original.zip":archive,"independent-audit.json":document(audit),"verification.json":members["verification.json"],"fresh.log":members["fresh.log"],"SHA256SUMS":members["SHA256SUMS"]}
print(json.dumps({k:v for k,v in audit.items() if k!="accepted_declarations"},indent=2),flush=True)
if "--archive" not in sys.argv:
    raise SystemExit(0)
root=config["store"]+"/"
branch=config["branch"]
blobs={}
for name,content in outputs.items():
    obj=api("POST","git/blobs",{"content":base64.b64encode(content).decode(),"encoding":"base64"})
    assert obj["sha"]==git_blob(content)
    blobs[root+name]=obj["sha"]
for attempt in range(4):
    head=api("GET","git/ref/heads/"+branch)["object"]["sha"]
    current=api("GET","git/commits/"+head)
    subtree=current["tree"]["sha"]
    for segment in config["store"].split("/"):
        children={e["path"]:e for e in api("GET","git/trees/"+subtree)["tree"]}
        if segment not in children:
            subtree=None
            break
        assert children[segment]["type"]=="tree", segment
        subtree=children[segment]["sha"]
    if subtree:
        current_files={e["path"]:e["sha"] for e in api("GET","git/trees/"+subtree)["tree"]}
        for n in outputs:
            assert n not in current_files or current_files[n]==blobs[root+n], "conflicting preexisting receipt: "+n
    tree=api("POST","git/trees",{"base_tree":current["tree"]["sha"],"tree":[{"path":p,"mode":"100644","type":"blob","sha":s} for p,s in blobs.items()]})
    if tree["sha"]==current["tree"]["sha"]:
        print("The exact raw archive and audit are already on "+head)
        break
    commit=api("POST","git/commits",{"message":"Retain the authenticated 78-declaration finite ring obstruction receipt","tree":tree["sha"],"parents":[head]})
    try:
        updated=api("PATCH","git/refs/heads/"+branch,{"sha":commit["sha"],"force":False})
    except subprocess.CalledProcessError:
        if api("GET","git/ref/heads/"+branch)["object"]["sha"]==head:
            raise
        continue
    assert updated["object"]["sha"]==commit["sha"]
    for name,sha in blobs.items():
        assert api("GET","contents/"+name+"?ref="+commit["sha"])["sha"]==sha
    print("All five objects verified at "+commit["sha"],flush=True)
    break
else:
    raise RuntimeError("concurrent branch changes prevented four guarded fast forwards")
