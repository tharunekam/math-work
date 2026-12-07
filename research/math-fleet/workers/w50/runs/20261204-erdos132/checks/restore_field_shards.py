"""Restore the four original-field shards from this workflow run and verify every byte."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tarfile
from tempfile import TemporaryDirectory
from zipfile import ZipFile

REPO = "tharunekam/math-work"
FORMAL = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
UPSTREAM = "c1a53355e87d4b3de385e529134a803bd289bb2c"
CERTIFICATES = "b911e3058a333962266010341efc58c06f80eb45"
FILENAME = re.compile(r"(?:[A-Za-z][A-Za-z0-9_]*|OMAStatements/S_erdos_132)\.(?:lean|ir|olean(?:\.(?:server|private))?)\Z")

def digest(path):
    with path.open("rb") as data:
        return hashlib.file_digest(data, "sha256").hexdigest()

def api(endpoint):
    return json.loads(subprocess.check_output(["gh", "api", f"repos/{REPO}/{endpoint}"]))

def unpack_checked(packed, hashes, temp, build):
    seen = set()
    extracted = temp/"member"
    with subprocess.Popen(["zstd","-qdc",str(packed)],stdout=subprocess.PIPE) as decoder:
        with tarfile.open(fileobj=decoder.stdout, mode="r|") as archive:
            for item in archive:
                key = item.name
                if not item.isfile() or not FILENAME.fullmatch(key) or key in seen or key not in hashes:
                    raise ValueError("unexpected archive member: "+key)
                seen.add(key)
                with archive.extractfile(item) as inp, extracted.open("wb") as out:
                    shutil.copyfileobj(inp, out)
                if digest(extracted) != hashes[key]:
                    raise ValueError("shard source or object checksum mismatch: "+key)
                target = build/key
                if target.exists():
                    if digest(target) != hashes[key]:
                        raise ValueError("inconsistent shared original module: "+key)
                    extracted.unlink()
                else:
                    target.parent.mkdir(parents=True, exist_ok=True)
                    shutil.move(extracted, target)
        while decoder.stdout.read(1024*1024):
            pass
        if decoder.wait():
            raise ValueError("truncated shard archive")
    if seen != set(hashes):
        raise ValueError("items missing from shard")

def restore(artifact, shard, source, temp, build):
    if artifact["expired"] or artifact["workflow_run"]["head_sha"] != source:
        raise ValueError("expired or mismatched producer")
    zip_file = temp/"payload.zip"
    with zip_file.open("wb") as out:
        subprocess.run(["gh","api",f"repos/{REPO}/actions/artifacts/{artifact['id']}/zip"], stdout=out, check=True)
    if "sha256:" + digest(zip_file) != artifact["digest"] or zip_file.stat().st_size != artifact["size_in_bytes"]:
        raise ValueError("GitHub artifact digest or size mismatch")
    packed = temp/"original.tar.zst"
    pages = [f"FieldExcludedPage{k:02}" for k in range(5*shard, 5*shard+5)]
    with ZipFile(zip_file) as zipped:
        manifest = json.loads(zipped.read("original-shard-manifest.json"))
        if (manifest["shard"], manifest["source"], manifest["formal"], manifest["upstream"],
            manifest["certificate_prerequisites"], manifest["pages"]) != (shard, source, FORMAL, UPSTREAM, CERTIFICATES, pages):
            raise ValueError("source, toolchain, prerequisite, or page mismatch")
        hashes = manifest["files"]
        for page in pages:
            report = json.loads(zipped.read(page+".json"))
            if (report["research_commit"] != source or report["formal_project"] != FORMAL
                or not report["clean"] or report["exit_status"] != 0 or report["source_sha256"] != hashes[page+".lean"]
                or page+".olean" not in hashes):
                raise ValueError("incomplete terminal grade for "+page)
        with zipped.open("original-shard.tar.zst") as data, packed.open("wb") as out:
            shutil.copyfileobj(data, out)
    zip_file.unlink()
    unpack_checked(packed, hashes, temp, build)
    return dict(id=artifact["id"], digest=artifact["digest"], pages=pages, files=len(seen))

def restore_run(run, source, build, receipt):
    if os.environ["GITHUB_REPOSITORY"] != REPO:
        raise ValueError("unexpected repository")
    remote = api(f"actions/runs/{run}/artifacts?per_page=100")["artifacts"]
    records = []
    for shard in range(4):
        matches = [a for a in remote if a["name"] == f"w50-original-field-table-agreement-{shard}"
                   and a["workflow_run"]["id"]==run]
        if len(matches) != 1:
            raise ValueError(f"expected a unique shard {shard} in run {run}")
        with TemporaryDirectory(dir=build.parent) as tmp:
            record = restore(matches[0], shard, source, Path(tmp), build)
            records.append(record)
            print("Restored", record, flush=True)
    (receipt/"atlas-inputs.json").write_text(json.dumps(dict(source=source,run=run,shards=records),indent=2)+"\n")

if __name__ == "__main__":
    build, receipt = map(Path, sys.argv[1:3])
    restore_run(int(os.environ["GITHUB_RUN_ID"]), os.environ["GITHUB_SHA"], build, receipt)
