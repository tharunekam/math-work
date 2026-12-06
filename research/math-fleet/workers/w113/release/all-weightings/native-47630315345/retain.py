"""Authenticate and preserve both original mathematical verdict archives from the one joint producer."""
import base64
import hashlib
import json
from pathlib import Path
import subprocess
import zipfile

ROOT = Path(__file__).resolve().parent
REPO = "repos/tharunekam/math-work/"
ORIGINAL = 47630315345
JOB = 146021113816
HEAD = "0257cd425103ca43b01f644d912988fc463d99e6"
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

def sha(data):
    return hashlib.sha256(data).hexdigest()

def git_blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + bytes(1) + data).hexdigest()

def api(path, payload=None):
    command = ["gh", "api", REPO + path]
    data = None
    if payload is not None:
        command += ["--method", "POST", "--input", "-"]
        data = json.dumps(payload).encode()
    return json.loads(subprocess.check_output(command, input=data))

def expect(test, text):
    if not test:
        raise ValueError(text)

def original_zip(row, directory):
    item = api("actions/artifacts/" + str(row["id"]))
    expect(item["workflow_run"]["id"] == ORIGINAL and item["workflow_run"]["head_sha"] == HEAD, "unexpected artifact origin")
    expect(item["name"] == row["name"] and item["size_in_bytes"] == row["bytes"] and item["digest"] == "sha256:" + row["sha256"], "original artifact metadata")
    out = directory / (str(row["id"]) + "-original.zip")
    with out.open("wb") as stream:
        subprocess.run(["gh", "api", REPO + "actions/artifacts/" + str(row["id"]) + "/zip"], stdout=stream, check=True)
    raw = out.read_bytes()
    expect(len(raw) == row["bytes"] and sha(raw) == row["sha256"], "original ZIP bytes")
    return out

def store(path, data):
    blob = api("git/blobs", {"encoding": "base64", "content": base64.b64encode(data).decode()})["sha"]
    expect(blob == git_blob(data), "binary Git object")
    item = {"path": path, "sha": blob, "bytes": len(data), "sha256": sha(data)}
    print("ORIGINAL_NATIVE_GIT_BLOB " + json.dumps(item), flush=True)
    return item

def main():
    expected = json.loads((ROOT / "original-job-and-archives.json").read_bytes())
    run = api("actions/runs/" + str(ORIGINAL))
    job = api("actions/jobs/" + str(JOB))
    expect(run["head_sha"] == HEAD and run["head_branch"] == "research/math-fleet/w110" and run["conclusion"] == "success", "wrong source run")
    expect(job["run_id"] == ORIGINAL and job["conclusion"] == "success", "wrong producer job")
    steps = [x for x in job["steps"] if x["name"].startswith("Compile ")]
    expect(len(steps) == 2 and all(x["conclusion"] == "success" for x in steps), "both native commands must pass")
    positive = expected["native_output"]
    directory = Path("retained")
    directory.mkdir()
    paths = {}
    records = {}
    for row in expected["artifacts"]:
        archive = original_zip(row, directory)
        paths[archive.name] = archive.read_bytes()
        with zipfile.ZipFile(archive) as z:
            names = z.namelist()
            expect(z.testzip() is None and len(names) == len(set(names)), "invalid original ZIP directory")
            if row["id"] == 15989191638:
                verdict = z.read("fully-weighted-verdict.json")
                expect(json.loads(verdict) == positive, "changed full normalized theorem")
                paths["fully-weighted-verdict.json"] = verdict
                records["normalized"] = {}
                for name, meta in positive["modules"].items():
                    for suffix, key in [(".lean", "source_sha256"), (".olean", "olean_sha256"), (".log", "log_sha256")]:
                        expect(sha(z.read(name + suffix)) == meta[key], "native module member " + name + suffix)
                    trace = z.read(name + ".log")
                    for theorem, axioms in meta["axioms"].items():
                        expect(theorem.encode() in trace and set(axioms) == AXIOMS and b"sorryAx" not in trace, "native axiom trace")
                    paths[name + ".log"] = trace
                    records["normalized"][name] = meta
            else:
                expect(row["id"] == 15988973567, "unregistered archive")
                vp = z.read("verified.json")
                p = json.loads(vp)
                expect(sha(vp) == positive["parent_origin"]["receipt_sha256"] and p["verified"] and p["exit"] == 0, "mathematical parent receipt")
                expect(p["target"] == "Vega13Weighted.sparseHalf" and set(p["axioms"]) == AXIOMS, "parent mathematical scope")
                expect(sha(z.read("Vega13Weighted.olean")) == positive["parent_origin"]["object_sha256"] == p["olean_sha256"], "parent object")
                expect(sha(z.read("Vega13Weighted.lean")) == p["source_sha256"], "parent source")
                paths["Vega13Weighted.log"] = z.read("Vega13Weighted.log")
                records["parent_verified_json"] = sha(vp)
    manifest = {"original_run": ORIGINAL, "original_job": JOB, "original_head": HEAD, "members": records}
    entries = [store(name, data) for name, data in paths.items()]
    manifest["files"] = entries
    payload = (json.dumps(manifest, indent=2, sort_keys=True) + "\n").encode()
    entries.append(store("verified-archive-objects.json", payload))
    (directory / "verified-archive-objects.json").write_bytes(payload)
    print("ARCHIVES_AND_THEOREMS_VERIFIED", ORIGINAL, HEAD, flush=True)

if __name__ == "__main__":
    main()
