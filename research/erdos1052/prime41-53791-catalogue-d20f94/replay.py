"""Replay the original finite catalogue, and retain a receipt for each band."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time
import zipfile

ARCHIVE_SHA256 = "d898d165d214861eb6afb7db531503e06dd90057608f980a1f66e94a77d82da6"
LEAN_COMMIT = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
PREFIX = "Support53791Catalogue"
AUDIT = "Erdos1052.Support53791.Catalogue.covers"
EXPECTED = {"propext", "Classical.choice", "Quot.sound"}
order = ["Core", "Hints", "Lookup", "Inputs", "Coverage", "Finite",
         "Band2", "Band3", "Band4", "Band5", "Band6", "Band7", "Band1", "Band0", ""]


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main(archive, request, output):
    if output.exists() and any(output.iterdir()):
        raise ValueError("Replay needs an empty output directory")
    output.mkdir(parents=True, exist_ok=True)
    manifest = json.loads(request.read_text())
    if sha(archive) != ARCHIVE_SHA256 or manifest["archive_sha256"] != ARCHIVE_SHA256:
        raise ValueError("Original research archive digest differs")
    expected = {row["path"]:row["sha256"] for row in manifest["groups"]["catalogue"]}
    if set(expected) != {PREFIX+s+".lean" for s in order}:
        raise ValueError("Module inventory differs")
    version = subprocess.check_output(["lean","--version"], text=True).strip()
    if "version 4.33.1," not in version or LEAN_COMMIT not in version:
        raise ValueError(version)
    env = {**os.environ, "LEAN_PATH": str(output), "LEAN_NUM_THREADS": "1"}
    report = {"original_archive_sha256": ARCHIVE_SHA256, "lean": version,
              "initial_output_empty": True, "modules": {}}
    def record():
        (output/"receipt.json").write_text(json.dumps(report, indent=2)+"\n")
    def run(command, name):
        start = time.monotonic()
        log = output/(name+".log")
        with log.open("w") as stream:
            proc = subprocess.run(command, cwd=output, env=env, stdout=stream, stderr=stream)
        status = {"command": command, "exit": proc.returncode, "seconds": round(time.monotonic()-start,3),
                  "log": log.name, "log_sha256": sha(log)}
        print(name, status["exit"], status["seconds"],flush=True)
        return status
    with zipfile.ZipFile(archive) as zipped:
        for filename, digest in expected.items():
            source=output/filename
            source.write_bytes(zipped.read(filename))
            if sha(source)!=digest:
                raise ValueError(filename)
    verified=set()
    for suffix in order:
        module=PREFIX+suffix
        source=output/(module+".lean")
        imports=re.findall(r"^import (\w+)",source.read_text(),re.MULTILINE)
        deps=[m for m in imports if m!="Init"]
        row=report["modules"][module]={"source_sha256":sha(source),"dependencies":deps}
        missing=[d for d in deps if d not in verified]
        if missing:
            row["pending_dependencies"]=missing
            record()
            continue
        row["compiler"]=run(["lean","-j1","-DElab.async=false","-DwarningAsError=true","--root=.",
                             "-o",module+".olean",module+".lean"],module+".compile")
        record()
        if row["compiler"]["exit"]:
            continue
        row["object_sha256"]=sha(output/(module+".olean"))
        row["kernel"]=run(["leanchecker",module],module+".kernel")
        if not row["kernel"]["exit"]:
            verified.add(module)
        record()
    if PREFIX in verified:
        (output/"CatalogueAudit.lean").write_text(f"import {PREFIX}\nset_option pp.width 1000\n#print axioms {AUDIT}\n")
        row=report["axioms"]=run(["lean","-j1","-DwarningAsError=true","--root=.","CatalogueAudit.lean"],"audit")
        contents=(output/"audit.log").read_text().strip()
        match = re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^]]+)\])",contents)
        if row["exit"] or not match or match[1]!=AUDIT or (set(match[2].split(", ")) if match[2] else set()) - EXPECTED:
            record()
            raise ValueError("Unexpected public theorem audit: "+contents)
    record()
    return 0 if len(verified)==len(order) else 1

if __name__=="__main__":
    if len(sys.argv)!=4:
        raise SystemExit("Usage: python3 replay.py FROZEN_ZIP FROZEN_REQUEST_JSON EMPTY_DIRECTORY")
    raise SystemExit(main(*(Path(s).resolve() for s in sys.argv[1:])))
