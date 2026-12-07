"""Compile the complete 113,917-window two-profile source with pinned Lean."""
from pathlib import Path
import hashlib
import json
import os
import re
import resource
import subprocess
import sys
import time


def require(test, message):
    if not test:
        raise ValueError(message)


def main():
    source, manifest_path, evidence = map(lambda p: Path(p).resolve(), sys.argv[1:])
    evidence.mkdir()
    manifest = json.loads(manifest_path.read_bytes())
    data = source.read_bytes()
    require(len(data) == manifest["source_bytes"] <= 524288 and
            hashlib.sha256(data).hexdigest() == manifest["source_sha256"], "Source binding")
    require(subprocess.check_output(["lean","--githash"],text=True).strip() == manifest["compiler"], "Compiler")
    version = subprocess.check_output(["lean","--version"],text=True).strip()
    require("version 4.33.1," in version, "Version")
    command = ["lean","-j1","-DwarningAsError=true","-o",str(evidence/"GreenTwoProfiles.olean"),source.name]
    started = time.monotonic()
    with (evidence/"lean.stdout").open("wb") as out, (evidence/"lean.stderr").open("wb") as err:
        process = subprocess.Popen(command,cwd=source.parent,stdout=out,stderr=err)
        try:
            status = process.wait(timeout=1800)
        except subprocess.TimeoutExpired:
            process.kill()
            process.wait()
            status = 124
    stdout = (evidence/"lean.stdout").read_text()
    stderr = (evidence/"lean.stderr").read_text()
    record = {"command":command,"compiler":version,"git_commit":os.environ["GITHUB_SHA"],
              "source_sha256":manifest["source_sha256"],"source_bytes":len(data),
              "exit_status":status,"wall_seconds":time.monotonic()-started,
              "maxrss_bytes_on_Darwin":resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,
              "original_target":manifest["target"],"enforced_timeout_seconds":1800}
    (evidence/"execution.json").write_text(json.dumps(record,indent=2)+"\n")
    print(stdout,flush=True)
    print(stderr,file=sys.stderr,flush=True)
    require(status==0 and not stderr.strip(), "Lean did not accept the complete source")
    marker = re.escape("'" + manifest["target"] + "'")
    audit = re.fullmatch(marker + r" depends on axioms:\s*\[([^\]]*)\]", stdout.strip())
    if audit:
        axioms=[t.strip() for t in audit[1].split(",")]
    else:
        require(stdout.strip() == "'" + manifest["target"] + "' does not depend on any axioms", "Unexpected diagnostics")
        axioms=[]
    require(set(axioms)<={"propext","Classical.choice","Quot.sound"}, "Nonstandard axioms")
    record.update(status="PASSED",axioms=axioms,olean_sha256=hashlib.sha256((evidence/"GreenTwoProfiles.olean").read_bytes()).hexdigest())
    (evidence/"summary.json").write_text(json.dumps(record,indent=2)+"\n")
    print(json.dumps(record),flush=True)


if __name__=="__main__":
    main()
