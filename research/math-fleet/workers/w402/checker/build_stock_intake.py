"""Build the publisher archive from original clean action bytes. Verify before staging any file."""
import argparse
import base64
import hashlib
import json
from pathlib import Path, PurePosixPath
import zipfile


FORMAL = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
LEAN = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"


def digest(data):
    return hashlib.sha256(data).hexdigest()


def git_blob(data):
    return hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()


def member(archive, name):
    candidates = [p for p in archive.namelist() if PurePosixPath(p).name == name]
    if len(candidates) != 1:
        raise ValueError("expected exactly one original receipt member named "+name)
    return archive.read(candidates[0])


def residual_commit(worker, archive_path, plan, distance):
    target, = (row for row in plan["targets"] if row["distance"] == distance)
    signed = {row["path"]: row for row in plan["prior_signed_reductions"]}
    required = [signed[path] for path in target["prerequisites"]] + [target]
    with zipfile.ZipFile(archive_path) as archive:
        checked = json.loads(archive.read("packet/clean-tree.json"))
        commit = base64.b64decode(checked["raw_commit_base64"], validate=True)
        obj = hashlib.sha1(b"commit " + str(len(commit)).encode() + b"\0" + commit).hexdigest()
        header = commit.split(b"\n\n", 1)[0].splitlines()
        tree = [line[5:].decode() for line in header if line.startswith(b"tree ")]
        parents = [line[7:].decode() for line in header if line.startswith(b"parent ")]
        expected_paths = [row["path"] for row in required]
        packed = archive.read("packet/objects.pack")
        lint = json.loads(archive.read("packet/target-lint.json"))
        if (checked["base"] != plan["base"] or parents != [plan["base"]] or tree != [checked["tree"]]
                or obj != checked["head"] or checked["target"] != target or checked["checked_inputs"] != required
                or checked["added"] != expected_paths or digest(packed) != checked["pack_sha256"]
                or len(packed) != checked["pack_bytes"] or lint.get("ok") is not True
                or lint.get("file") != target["path"]):
            raise ValueError("the clean candidate differs from the registered graph and canonical base")
        for row in required:
            raw = (worker / row["source"]).read_bytes()
            if (archive.read("packet/files/" + row["path"]) != raw or len(raw) != row["bytes"]
                    or digest(raw) != row["sha256"] or git_blob(raw) != row["blob"]):
                raise ValueError("the clean candidate contains an unverified import or proof")
    return {"base": plan["base"], "head": checked["head"], "files": required}


def build(worker, package, artifact, metadata, run_file, job_file, output, indices=None):
    registration = json.loads((worker/"publication/stock-intakes.json").read_bytes())[package]
    spec = json.loads((worker/registration["manifest"]).read_bytes())
    required = registration["indices"]
    selected = required if indices is None else indices
    if not selected or len(set(selected)) != len(selected) or not set(selected) <= set(required):
        raise ValueError("choose distinct indices from the registered packet")
    selected = [i for i in required if i in selected]
    # A finished aggregate check may have rejected a sibling. Its verified members
    # retain their own complete upstream checker verdicts, commands and exit codes.
    partial = selected != required
    allowed = ("success", "failure") if partial else ("success",)
    run = json.loads(run_file.read_bytes())
    jobs = json.loads(job_file.read_bytes())["jobs"]
    job = next((candidate for candidate in jobs if candidate["id"] == registration["job"]), None)
    matrix = "expected_job" in registration
    if (run["id"] != registration["run"] or run["path"] != registration["path"]
            or run["repository"]["full_name"] != "tharunekam/math-work" or run["head_sha"] != registration["worker"]
            or run["head_branch"] != "research/math-fleet/w402" or job is None
            or job["run_id"] != run["id"] or job["conclusion"] not in allowed or job["status"] != "completed"):
        raise ValueError("the registered clean stock job has no complete applicable verdict")
    if matrix:
        if job["name"] != registration["expected_job"] or job["conclusion"] != "success":
            raise ValueError("incorrect original matrix member")
    elif (run["conclusion"] not in allowed or run["status"] != "completed"
          or len(jobs) != 1 or job["conclusion"] != run["conclusion"]):
        raise ValueError("aggregate verification status changed")
    zip_info = json.loads(metadata.read_bytes())
    expected_name = registration.get("artifact")
    if expected_name is None:
        expected_name = ("w402-two-reductions-" if package == "pair" else "w402-far-steps-") + str(run["id"])
    if (zip_info["name"] != expected_name or zip_info["workflow_run"]["id"] != run["id"] or zip_info["workflow_run"]["head_sha"] != run["head_sha"]
            or zip_info["digest"] != "sha256:"+digest(artifact.read_bytes())
            or artifact.stat().st_size != zip_info["size_in_bytes"]):
        raise ValueError("artifact identity or original archive bytes changed")
    if "clean_residual" in registration:
        spec = residual_commit(worker, artifact, spec, registration["clean_residual"])
    sources = spec["files"] if "files" in spec else spec["rows"]
    if "prerequisite_index" in registration:
        parent = sources[registration["prerequisite_index"]]
        prerequisites = {i:(parent["path"],parent["blob"]) for i in required}
        selection = [sources[i]["path"] for i in registration.get("selection_indices",required)]
    elif package == "pair":
        parent = spec["prerequisite"]
        prerequisites = {0:(parent["path"], parent["sha"]), 1:(sources[0]["path"], sources[0]["blob"])}
        selection = [sources[i]["path"] for i in required]
    else:
        prerequisites = {i:(sources[1 if i == 2 else 2]["path"],sources[1 if i == 2 else 2]["blob"]) for i in required}
        selection = [sources[i]["path"] for i in [2,5,4,3]]
    rows, payload = [], {}
    with zipfile.ZipFile(artifact) as archive:
        if (member(archive,"selection.txt").decode().splitlines() != selection
                or member(archive,"revisions.txt").decode().splitlines() != [spec["head"],FORMAL,MATHLIB,run["head_sha"]]
                or LEAN not in member(archive,"lean-version.txt").decode()
                or member(archive,"source-sha256.txt").decode().splitlines() !=
                [f["sha256"]+"  "+f["path"] for f in sources]):
            raise ValueError("checker selection, source list, pinned revision or compiler changed")
        for i in selected:
            f = sources[i]
            path = f["path"]
            stem = PurePosixPath(path).stem
            raw = (worker/f["source"]).read_bytes()
            if (len(raw) != f["bytes"] or digest(raw) != f["sha256"] or git_blob(raw) != f["blob"]
                    or archive.read("packet/files/"+path) != raw):
                raise ValueError("published and checked Lean bytes differ at "+path)
            receipt = member(archive, stem+"-verdict.json")
            verdict = json.loads(receipt)
            pre, pre_blob = prerequisites[i]
            if (verdict.get("verdict") != "accepted" or verdict.get("ok") is not True or verdict.get("errors") != []
                    or verdict.get("type") != ("reduction" if path.startswith("reductions/") else "step")
                    or verdict.get("file") != path or verdict.get("prerequisite") != pre
                    or member(archive, stem+"-checker.exit").strip() != b"0"
                    or member(archive, stem+"-command.txt").decode().strip() !=
                    "bash /repo/tools/check.sh "+path+" /out/verdict.json"):
                raise ValueError("original stock checker rejected the source or prerequisite at "+path)
            prefix = "verification/oma-publication/"
            source_path = prefix+path
            verdict_path = prefix+"receipts/"+stem+".json"
            rows.append({"path":path,"blob":f["blob"],"source":source_path,"sha256":f["sha256"],
                         "receipt":verdict_path,"receipt_sha256":digest(receipt),
                         "kind":"new reduction" if path.startswith("reductions/") else "new exact proof",
                         "source_commit":registration["source"],"source_branch":"research/math-fleet/w402",
                         "source_path":"research/math-fleet/workers/w402/"+f["source"],"author_worker":"w402",
                         "checked_against":spec["base"],"prerequisite_path":pre,"prerequisite_blob":pre_blob,
                         "checker_run":run["id"],"checker_job":job["id"],"verified_clean_commit":spec["head"],
                         "formal_commit":FORMAL,"mathlib_commit":MATHLIB})
            payload[source_path] = raw
            payload[verdict_path] = receipt
    output.mkdir(parents=True, exist_ok=True)
    for name, data in payload.items():
        dest = output/name
        dest.parent.mkdir(parents=True, exist_ok=True)
        if dest.exists() and dest.read_bytes() != data:
            raise ValueError("existing archive output conflicts at "+name)
        dest.write_bytes(data)
    manifest={"files":rows,"ordered_paths":[f["path"] for f in rows],"archive":zip_info["id"],
              "registered_indices":required,"verified_indices":selected,"original_run_conclusion":run["conclusion"],
              "archive_sha256":zip_info["digest"],"upstream":"lefttosolve2/open-math-agents"}
    (output/"verified-intake.json").write_text(json.dumps(manifest,indent=2)+"\n",encoding="utf-8")
    return manifest


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("package",help="entry in publication/stock-intakes.json")
    for arg in ["worker","artifact","metadata","run_file","job_file","output"]:
        parser.add_argument(arg,type=Path)
    parser.add_argument("--indices", type=int, nargs="+",
                        help="archive these individual accepted members of the original completed clean run")
    build(**vars(parser.parse_args()))
