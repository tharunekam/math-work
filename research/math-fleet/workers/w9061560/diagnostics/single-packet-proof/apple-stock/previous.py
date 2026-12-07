"""Recover the original four Linux archives and print verified original ZIP blocks."""
import base64
import hashlib
import io
import json
import pathlib
import re
import subprocess
import sys
import zipfile

def check(ok, reason):
    if not ok:
        raise ValueError(reason)

def get(endpoint):
    return subprocess.check_output(["gh", "api", "repos/tharunekam/math-work/" + endpoint])

def sha(data):
    return hashlib.sha256(data).hexdigest()

def main():
    config = json.loads(pathlib.Path(sys.argv[1]).read_bytes())
    root = pathlib.Path(sys.argv[2])
    root.mkdir(parents=True, exist_ok=True)
    receipts = []
    for pin in config["original_negative_artifacts"]:
        name, artifact = pin["leaf"], pin["artifact"]
        job = json.loads(get(f"actions/jobs/{pin['job']}"))
        meta = json.loads(get(f"actions/artifacts/{artifact}"))
        check(job["run_id"] == 47722837116 and job["conclusion"] == "failure", "Original Linux job")
        check(meta["workflow_run"]["id"] == job["run_id"] and meta["workflow_run"]["head_sha"] == config["negative_worker"], "Original source binding")
        check(meta["id"] == artifact and meta["size_in_bytes"] == pin["bytes"] and meta["digest"] == "sha256:" + pin["sha256"], "Original artifact metadata")
        data = get(f"actions/artifacts/{artifact}/zip")
        check(len(data) == pin["bytes"] and sha(data) == pin["sha256"], "Original ZIP digest")
        with zipfile.ZipFile(io.BytesIO(data)) as z:
            members = z.namelist()
            check(len(members) == len(set(members)) and all("/" not in n and "\\" not in n for n in members), "Original ZIP member names")
            sums = z.read("SHA256SUMS").decode().splitlines()
            entries = [re.fullmatch(r"([0-9a-f]{64})  \./([^/]+)", line) for line in sums]
            check(all(entries) and set(x[2] for x in entries) == set(members) - {"SHA256SUMS"} and len(sums) == len(members)-1, "Original per-file checksum set")
            check(all(sha(z.read(x[2])) == x[1] for x in entries), "A stock member changed")
            verdict = json.loads(z.read("verdict.json"))
            original_input = json.loads(z.read("input.json"))
            check(verdict["file"] == "proofs/" + config["target"] + ".R1." + name + ".lean", "Registered original leaf")
            check(original_input["git_blob"] == config["negative_sources"][name] and original_input["worker_commit"] == config["negative_worker"] and original_input["canonical_base"] == config["negative_base"], "Original proof source mismatch")
            print("ORIGINAL_GREEN_REASON", name, json.dumps({k:verdict.get(k) for k in ("verdict","reason","log")},ensure_ascii=False), flush=True)
            encoded = base64.b64encode(data).decode()
            chunks = [encoded[i:i+2048] for i in range(0,len(encoded),2048)]
            for n, block in enumerate(chunks):
                print("ORIGINAL_GREEN_ARC",name,n,len(chunks),block,flush=True)
            (root / (name + ".zip")).write_bytes(data)
            receipts.append({"leaf":name,"source":original_input["git_blob"],"artifact":artifact,"sha256":sha(data),"members":len(members),"verdict":verdict})
    (root / "original-verdicts.json").write_text(json.dumps(receipts,indent=2)+"\n")

if __name__ == "__main__":
    main()
