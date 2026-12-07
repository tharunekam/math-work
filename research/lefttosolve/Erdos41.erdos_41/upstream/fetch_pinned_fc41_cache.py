"""Restore the 8,690 package modules imported by the pinned FC Erdős 41 object.

The adjacent manifest identifies the official Mathlib cache archive for each
module and its SHA-256. The public variant serves modern Lean modules.
--include-private also restores the two extra object sections used by legacy
imports. A completed export has a standard lib/lean tree.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import time
from urllib.request import urlopen


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def replace_json(path, value):
    with tempfile.NamedTemporaryFile("w", dir=path.parent, delete=False) as stream:
        temporary = Path(stream.name)
        json.dump(value, stream, sort_keys=True, separators=(",", ":"))
        stream.write("\n")
    temporary.replace(path)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--manifest", type=Path, default=Path(__file__).with_name("fc41-cache-archives.json.gz"))
    parser.add_argument("--leantar", default="leantar")
    parser.add_argument("--jobs", type=int, default=6)
    parser.add_argument("--include-private", action="store_true")
    parser.add_argument("--module", action="append", default=[], help="Restore only this named module; repeatable")
    options = parser.parse_args()
    if options.jobs < 1:
        parser.error("--jobs must be positive")
    with gzip.open(options.manifest, "rt", encoding="utf-8") as stream:
        data = json.load(stream)
    modules = data["modules"]
    if len(modules) != 8690 or len({record[0] for record in modules}) != 8690:
        raise ValueError("The manifest must contain the whole external FC41 dependency closure")
    if options.module:
        wanted = set(options.module)
        modules = [r for r in modules if r[0] in wanted]
        if len(modules) != len(wanted):
            raise ValueError("A requested module was absent from the original dependency closure")
    output = options.output.resolve()
    library = output/"lib/lean"
    checks = output/"cache-checks"
    unpack = output/"unpack-tmp"
    for folder in (library, checks, unpack):
        folder.mkdir(exist_ok=True, parents=True)
    extensions = [".olean", ".ir.sig", ".ir"]
    if options.include_private:
        extensions.extend([".olean.server", ".olean.private"])

    def load(record):
        name, key, archive_sha = record
        if len(key) != 16 or len(archive_sha) != 64 or not all(p.isidentifier() for p in name.split(".")):
            raise ValueError("Malformed module identity "+name)
        if any(c not in "0123456789abcdef" for c in key+archive_sha):
            raise ValueError("Malformed archive identity "+name)
        rel = Path(*name.split("."))
        stem = library/rel
        receipt = checks/(key+".json")
        if receipt.is_file():
            prior = json.loads(receipt.read_text())
            if prior["archiveSHA256"] == archive_sha and all(
                ext in prior["files"] and stem.with_suffix(ext).is_file() and
                    digest(stem.with_suffix(ext)) == prior["files"][ext] for ext in extensions
            ):
                return name
        with tempfile.TemporaryDirectory(dir=unpack) as tmp:
            stage = Path(tmp)
            archive = stage/"module.ltar"
            url = "https://lakecache.blob.core.windows.net/mathlib4-master/f/"+key+".ltar"
            for attempt in range(3):
                try:
                    with urlopen(url, timeout=45) as remote, archive.open("wb") as local:
                        shutil.copyfileobj(remote, local)
                    if digest(archive) != archive_sha:
                        raise ValueError("Official cache checksum mismatch for "+name)
                    break
                except OSError:
                    if attempt == 2:
                        raise
                    time.sleep(1+attempt)
            subprocess.run([options.leantar,"--jobs","1","-C",str(stage),"-x",str(archive)],
                           check=True, stdout=subprocess.DEVNULL)
            candidates = [f for f in stage.rglob(rel.name+".olean") if
                          tuple(f.parts[-len(rel.parts):]) == rel.with_suffix(".olean").parts]
            if len(candidates) != 1:
                raise ValueError("Unexpected module layout for "+name)
            public = candidates[0]
            stem.parent.mkdir(exist_ok=True, parents=True)
            files = {}
            for extension in extensions:
                source = public.with_suffix(extension)
                if not source.is_file():
                    raise ValueError("Missing "+extension+" for "+name)
                files[extension] = digest(source)
                with tempfile.NamedTemporaryFile(dir=stem.parent, delete=False) as local:
                    temporary = Path(local.name)
                    with source.open("rb") as stream:
                        shutil.copyfileobj(stream, local)
                if digest(temporary) != files[extension]:
                    raise ValueError("File copy failed for "+name)
                os.replace(temporary, stem.with_suffix(extension))
        replace_json(receipt, {"name":name,"archiveSHA256":archive_sha,"files":files})
        return name

    with ThreadPoolExecutor(max_workers=options.jobs) as workers:
        for number, _ in enumerate(workers.map(load, modules), 1):
            if number % 250 == 0:
                print("Checked",number,"of",len(modules),"modules",flush=True)
    result = {k:v for k,v in data.items() if k != "modules"}
    result.update({"modules":len(modules),"private":options.include_private,"manifestSHA256":digest(options.manifest)})
    result["complete"] = len(modules) == 8690
    replace_json(output/("restore-receipt.json" if result["complete"] else "restore-subset-receipt.json"),result)
    print("Restored full closure" if result["complete"] else "Restored selected modules", json.dumps(result,sort_keys=True))


if __name__ == "__main__":
    main()
