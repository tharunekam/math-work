"""Restore the complete ordinary Lean import of the retained six-site classifier.

The immutable Actions ZIP digest is supplied by the caller. This routine
also checks the internal public and private source receipts, all compiled
object bytes, the exact 111-root coverage, and the bare-import test.
"""
import argparse
import hashlib
import json
import os
import re
import shutil
import tempfile
from pathlib import Path
from zipfile import ZipFile

PRODUCER = "385499fdce772ede8df7d08b1eae1c8d809a4dc8"
RUN = "47557699978"
LEAN = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
PRIVATE_SOURCE_MANIFEST = "cebd131e68951572f13020904c48f174621c4841c7bd151ed62c853cdd7af23c"
PUBLIC = {
    "RetainedSixClassification": "acbc3890959a2d19766b64cb4519c3d2f07e67aeb5b1783b435ead3cce29d5d1",
    "RetainedSixIsolated": "0a6c1f85b343caf152a7e79d3d05b8ef6f59ef09f0f34798b4984eeb2901f283",
}
OBJECT = re.compile(r"[A-Z][A-Za-z0-9]*\.olean(?:\.(?:private|server))?")
MODULE = re.compile(r"[A-Z][A-Za-z0-9]*")
HASH = re.compile(r"[a-f0-9]{64}")


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(stream):
    return hashlib.file_digest(stream, "sha256").hexdigest()


def check_grade(grade, source_hash, object_hash, module):
    require(grade["exit"] == 0 and LEAN in grade["lean"], "unexpected kernel grade: " + module)
    require(grade["source_sha256"] == source_hash and grade["object_sha256"] == object_hash,
            "source or kernel object differs: " + module)
    require(grade["audit"].startswith("Axiom audit passed") and "sorryAx" not in grade["stdout"],
            "axiom audit failed: " + module)


def install(archive, output, expected_sha256):
    require(HASH.fullmatch(expected_sha256), "expected a full immutable ZIP SHA-256")
    with archive.open("rb") as stream:
        require(digest(stream) == expected_sha256, "Actions ZIP digest differs")
    require(not output.exists(), "output already exists")
    output.parent.mkdir(parents=True, exist_ok=True)
    with ZipFile(archive) as z, tempfile.TemporaryDirectory(dir=output.parent) as tmp:
        require(len(z.namelist()) == len(set(z.namelist())), "duplicate ZIP entries")
        data = json.loads(z.read("traditional-release.json"))
        require(data["source_commit"] == PRODUCER and data["github_run"] == RUN,
                "unexpected traditional release producer")
        require(data["statement"] == "Erdos132.Coverage.RetainedSixClassification.classify",
                "unexpected theorem endpoint")
        imports = data["import_sha256"]
        private_sources = data["private_source_sha256"]
        canonical = json.dumps(private_sources, sort_keys=True, separators=(",", ":")).encode("ascii")
        require(hashlib.sha256(canonical).hexdigest() == PRIVATE_SOURCE_MANIFEST,
                "input sources differ from the twelve individually verified producer transcripts")
        seen_roots, seen_modules = set(), set()
        for shard in data["numeric_private_shards"]:
            first, last = shard["first"], shard["last"]
            r = set(range(first, last+1))
            require(r and not r & seen_roots, "overlapping or empty producer range")
            seen_roots.update(r)
            marker = z.read(f"private-receipts/private-{first}-{last}-closure.json")
            require(hashlib.sha256(marker).hexdigest() == shard["receipt_sha256"], "wrong shard receipt")
            row = json.loads(marker)
            require((row["first"], row["last"], len(row["modules"])) == (first, last, shard["modules"]),
                    "shard range or size differs")
            for name in row["modules"]:
                require(MODULE.fullmatch(name) and name not in seen_modules, "duplicate or invalid source module")
                seen_modules.add(name)
                receipt = z.read("private-receipts/" + name + ".checked.json")
                require(hashlib.sha256(receipt).hexdigest() == row["sha256"][name+".checked.json"],
                        "private receipt differs: " + name)
                check_grade(json.loads(receipt), private_sources[name+".lean"], imports[name+".olean"], name)
        require(seen_roots == set(range(5359, 5470)) and len(seen_modules) == 1955
                and set(private_sources) == {name+".lean" for name in seen_modules},
                "incomplete original numerical import closure")
        for i in seen_roots:
            require(f"ProjectionR{i}.olean" in imports, "missing original private root object")
        public = json.loads(z.read("kernel-and-compiled-closure.json"))
        require(public["roots"] == list(range(5359,5470)) and set(public["grades"]) == set(PUBLIC),
                "universal source coverage differs")
        for name, expected in PUBLIC.items():
            source = z.read("source/"+name+".lean")
            require(hashlib.sha256(source).hexdigest() == expected, "public source differs: "+name)
            check_grade(public["grades"][name], expected, imports[name+".olean"], name)
        probe = z.read("traditional/GitTraditionalRetained.lean")
        require(probe.startswith(b"import RetainedSixClassification\n"), "missing ordinary-import probe")
        with z.open("traditional/GitTraditionalRetained.olean") as f:
            check_grade(data["private_grade"], hashlib.sha256(probe).hexdigest(), digest(f), "GitTraditionalRetained")
        folder = Path(tmp)/"imports"
        folder.mkdir()
        for name, sha in imports.items():
            require(OBJECT.fullmatch(name) and HASH.fullmatch(sha), "invalid import inventory")
            dest = folder/name
            with z.open("imports/"+name) as src, dest.open("xb") as out:
                shutil.copyfileobj(src, out)
            with dest.open("rb") as f:
                require(digest(f) == sha, "restored object differs: "+name)
        for name in PUBLIC:
            (folder/(name+".lean")).write_bytes(z.read("source/"+name+".lean"))
        os.rename(folder, output)
    return len(seen_modules), len(imports)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--sha256", required=True)
    args = parser.parse_args()
    modules, files = install(args.archive, args.output, args.sha256)
    print(f"Verified {modules} source receipts and {files} compiled facets in {args.output}")
