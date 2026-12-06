"""Extract the actual already-accepted donor sources from three SHA-bound original archives."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import zipfile

HERE = Path(__file__).resolve().parent
PINS = json.loads((HERE / "request.json").read_bytes())
OUT = Path("result").resolve()
OUT.mkdir(exist_ok=True)
REPO = os.environ["GITHUB_REPOSITORY"]

def digest(data):
    return hashlib.sha256(data).hexdigest()

def metadata(suffix):
    return json.loads(subprocess.check_output(["gh", "api", "repos/"+REPO+suffix]))

records = {}
geometry_pins = json.loads((HERE / "native-inputs.json").read_bytes())
roots = PINS["groups"][os.environ["W160_GROUP"]]
donor_ids = sorted(set(d for r in roots for d in geometry_pins[str(r)]["donors"]))
cache = {}
checked_zip = set()
def get_meta(endpoint):
    if endpoint not in cache:
        cache[endpoint] = metadata(endpoint)
    return cache[endpoint]
for donor_id in donor_ids:
    row = PINS["original_donors"][str(donor_id)]
    root = row["root"]
    name = "Root"+str(root)
    target = "W160Ten"+name+".sparse_root"
    run = get_meta("/actions/runs/"+str(row["run"]))
    job = get_meta("/actions/jobs/"+str(row["job"]))
    art = get_meta("/actions/artifacts/"+str(row["artifact"]))
    assert run["id"] == row["run"] and run["head_sha"] == row["head"] and run["conclusion"] == "success"
    assert job["run_id"] == row["run"] and job["id"] == row["job"] and job["conclusion"] == "success"
    assert art["id"] == row["artifact"] and art["name"] == row["artifact_name"] and not art["expired"]
    assert art["size_in_bytes"] == row["bytes"] and art["digest"] == "sha256:"+row["sha256"]
    directory = OUT / "original-donors" / str(root)
    directory.mkdir(parents=True)
    archive = OUT / "original-donors" / (str(row["artifact"])+".zip")
    if not archive.is_file():
        with archive.open("wb") as output:
            subprocess.run(["gh","api","repos/"+REPO+"/actions/artifacts/"+str(row["artifact"])+"/zip"],
                           check=True,stdout=output)
    raw = archive.read_bytes()
    assert len(raw) == row["bytes"] and digest(raw) == row["sha256"]
    with zipfile.ZipFile(archive) as z:
        if row["artifact"] not in checked_zip:
            assert z.testzip() is None and len(z.namelist()) == len(set(z.namelist()))
            checked_zip.add(row["artifact"])
        catalogue = json.loads(z.read("catalogue.json"))
        checked = json.loads(z.read("check.json"))
        source = z.read("sources/"+name+".lean")
        raw_log = z.read(name+".log")
        checked_row = checked["modules"][name]
        h = digest(source)
        assert checked["worker_commit"] == catalogue["worker_commit"] == row["head"]
        assert PINS["lean_commit"] in checked["lean"] and "version 4.33.1" in checked["lean"]
        assert catalogue["shard"] == row["shard"] and str(root) in catalogue["roots"]
        assert catalogue["roots"][str(root)]["source_sha256"] == checked_row["source_sha256"] == h
        assert checked_row["exit"] == 0 and target in checked_row["axioms"]
        axioms = checked_row["axioms"][target]
        assert set(axioms) <= {"propext","Classical.choice","Quot.sound"}
        original_input = source + ("\n#print axioms "+target+"\n").encode()
        assert digest(original_input) == checked_row["checker_input_sha256"]
        (directory/(name+".lean")).write_bytes(source)
        (directory/(name+".log")).write_bytes(raw_log)
        (directory/"native-module.json").write_text(json.dumps(checked_row,indent=2)+"\n")
        records[name] = {"original_job":row["job"],"original_run":row["run"],"archive_sha256":digest(raw),
                         "source_sha256":h,"bytes":len(source),"module":checked_row,
                         "runner_lean":checked["lean"]}
    print("VERIFIED ORIGINAL DONOR",name,json.dumps(records[name],sort_keys=True),flush=True)
(OUT/"original-donor-bindings.json").write_text(json.dumps(records,sort_keys=True,indent=2)+"\n")
