"""Run the canonical Rule 30 moving-matrix modules on the pinned stock Linux compiler."""
from pathlib import Path
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys

ROOT = Path(subprocess.check_output(["git","rev-parse","--show-toplevel"],text=True).strip()).resolve()
STUDY = Path(__file__).resolve().parent
TMP = Path(os.environ["RUNNER_TEMP"]).resolve()
REPO_STUDY = STUDY.relative_to(ROOT).as_posix()
PRIOR = REPO_STUDY+"/manifest.json"
PRIOR_BLOB = "ac7ad82edf6cecb279d71ad91e6ac7dcd8c78f1d"
RUNNER = "research/math-fleet/workers/w51/runs/w51-rule30-20261205t0806z/research/sharp-physical-density/verify.py"
RUNNER_SHA = "9a24f629ffbda96b8c8a97d0d3ff657922bc9e99452affc8bef2c5f218e67afa"
ARCHIVE = "https://github.com/leanprover/lean4/releases/download/v4.33.1/lean-4.33.1-linux.tar.zst"
ARCHIVE_SHA = "890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235"
COMPILER_COMMIT = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"

def sha(data):
    return hashlib.sha256(data).hexdigest()

def git_file(path):
    return subprocess.check_output(["git","cat-file","blob","HEAD:"+path],cwd=ROOT)

def git_blob(data):
    return hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()

def stock():
    if os.environ.get("W51_EXISTING_LEAN"):
        exe = Path(os.environ["W51_EXISTING_LEAN"]).resolve()
    else:
        archive=TMP/"w51-one-4.33.1.tar.zst"
        subprocess.run(["curl","--fail","--silent","--show-error","--location","--retry","3","--retry-all-errors",
                        "--output",str(archive),ARCHIVE],check=True)
        with archive.open("rb") as f:
            observed=hashlib.file_digest(f,"sha256").hexdigest()
        if observed!=ARCHIVE_SHA:
            raise ValueError("Official release digest mismatch")
        subprocess.run(["tar","--use-compress-program=zstd","--exclude=*.a","--exclude=*.ilean",
                        "--exclude=*.bc","--exclude=*.c","-xf",str(archive),
                        "lean-4.33.1-linux/bin/lean","lean-4.33.1-linux/lib"],cwd=TMP,check=True)
        exe=TMP/"lean-4.33.1-linux/bin/lean"
        archive.unlink()
    result=subprocess.check_output([str(exe),"--version"],text=True).strip()
    if COMPILER_COMMIT not in result:
        raise ValueError("Wrong stock compiler version: "+result)
    return str(exe),result

def main(phase):
    prior=git_file(PRIOR)
    if git_blob(prior)!=PRIOR_BLOB:
        raise ValueError("Prior canonical comb manifest changed")
    basis=json.loads(prior)["modules"]
    packet=json.loads(git_file(REPO_STUDY+"/matrix-manifest.json"))
    units={v["name"]:v for v in basis+packet["modules"]}
    scheduled=packet["phases"][phase]
    required=packet["prerequisites"][phase]
    src=git_file(RUNNER)
    if sha(src)!=RUNNER_SHA:
        raise ValueError("Strict checker driver identity failed")
    scope={"__name__":"w51_pinned_checker","__file__":str(ROOT/RUNNER)}
    exec(compile(src,RUNNER,"exec"),scope)
    output=scope["OUT"]
    result_dir=TMP/"w51-one-outputs"/phase
    result_dir.mkdir(parents=True,exist_ok=True)
    exe,version=stock()
    (result_dir/"lean-version.txt").write_text(version+"\n",encoding="utf-8")
    current=os.environ.get("GITHUB_SHA") or subprocess.check_output(["git","rev-parse","HEAD"],text=True).strip()
    accepted=set()
    received=set()
    for metadata in (TMP/"w51-one-inputs").glob("**/phase.json"):
        record=json.loads(metadata.read_bytes())
        if record["phase"] not in required:
            continue
        if (not record["complete"] or record["commit"]!=current or record["compiler"]!=COMPILER_COMMIT
                or record["phase"] in received):
            raise ValueError("Incorrect or duplicate prerequisite result: "+str(metadata))
        received.add(record["phase"])
        for item in record["records"]:
            name=item["module"]
            data=(metadata.parent/(name+".olean")).read_bytes()
            if (not item["accepted"] or name not in units or sha(data)!=item["object_sha256"]
                    or units[name]["sha256"]!=item["source_sha256"] or not data):
                raise ValueError("Prerequisite source/object verification failed: "+name)
            (output/(name+".olean")).write_bytes(data)
            accepted.add(name)
    if set(required)!=received:
        raise ValueError("Missing prerequisite phase records: "+str(set(required)-received))
    summary={"phase":phase,"commit":current,"compiler":COMPILER_COMMIT,"original_release_sha256":ARCHIVE_SHA,
             "records":[],"complete":False}
    def save():
        (result_dir/"phase.json").write_text(json.dumps(summary,indent=2)+"\n",encoding="utf-8")
    save()
    for name in scheduled:
        unit=units[name]
        data=git_file(unit["path"])
        if sha(data)!=unit["sha256"] or len(data)!=unit["bytes"]:
            raise ValueError("Source hash/size mismatch: "+name)
        if re.search(rb"\b(sorry|admit|axiom|sorryAx|native_decide|unsafe)\b",data):
            raise ValueError("Prohibited token: "+name)
        deps=re.findall(r"^import (W51\w+)$",data.decode("utf-8"),re.M)
        blocked=[dep for dep in deps if dep not in accepted]
        if blocked:
            summary["records"].append({"module":name,"accepted":False,"blocked_dependencies":blocked})
            save()
            continue
        (output/(name+".lean")).write_bytes(data)
        ok=scope["compile_module"](exe,name,unit["exports"],timeout=unit["timeout_seconds"])
        original=scope["RECORDS"][-1]
        summary["records"].append(original)
        for ext in [".lean",".stdout",".stderr",".olean"]:
            path=output/(name+ext)
            if path.exists():
                shutil.copy2(path,result_dir/path.name)
        save()
        if ok:
            accepted.add(name)
    summary["complete"]=len(summary["records"])==len(scheduled) and all(r["accepted"] for r in summary["records"])
    save()
    return 0 if summary["complete"] else 1

if __name__=="__main__":
    sys.exit(main(sys.argv[1]))
