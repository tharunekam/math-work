"""Authenticate the entire numeric AP-only package before importing one Lean declaration."""
import hashlib
import json
from pathlib import Path
import sys
import zipfile

archive,digest,expected_head,work=map(str,sys.argv[1:])
archive=Path(archive);work=Path(work);work.mkdir(exist_ok=True,parents=True)
def sha(x):return hashlib.sha256(x).hexdigest()
if sha(archive.read_bytes())!=digest.removeprefix("sha256:"):raise ValueError("Incorrect numeric archive")
with zipfile.ZipFile(archive) as z:
    def get(n):return z.read(n)
    p=json.loads(get("partition.json"))
    if (p["true_AP_words"],p["positive_AP17_edges"],p["chunk_count"],p["root_cut"],p["initial_ambient_state"])!=(201363,1920,1463,1462,{"red":[],"blue":0}):
        raise ValueError("Wrong normalized AP-only partition")
    mods=["APCore","APStates"]+[f"APShard{i:02}" for i in range(16)]+["APJoined"]
    details={}
    for mod in mods:
        info=json.loads(get(mod+".json"))
        src=get(mod+".lean");obj=get(mod+".olean");out=get(mod+".log").decode()
        if info["source_head"]!=expected_head or info["exit"]!=0 or sha(src)!=info["source_sha256"] or sha(obj)!=info["object_sha256"]:
            raise ValueError("Changed checked module "+mod)
        if info["stdout"]!=out or any(s in out for s in ["warning:","error:","sorryAx","Lean.ofReduceBool"]):
            raise ValueError("Invalid checker receipt "+mod)
        if mod!="APCore" and sha(src)!=p["sha256"][mod+".lean"]:raise ValueError("Numeric source no longer matches partition "+mod)
        for ext in ["olean","lean","json","log"]:
            (work/(mod+"."+ext)).write_bytes(get(mod+"."+ext))
        details[mod]=[info["object_sha256"],info["elapsed_seconds"]]
    if "'GreenAP256.templateEight' depends on axioms:" not in get("APJoined.log").decode():raise ValueError("Missing exact template root")
    (work/"partition.json").write_bytes(get("partition.json"))
    print(json.dumps({"archive_sha256":sha(archive.read_bytes()),"source_commit":expected_head,
        "source_certificate_sha256":p["binary_sha256"],"kernel_checked_cuts":p["chunk_count"],
        "modules":details},indent=2))
