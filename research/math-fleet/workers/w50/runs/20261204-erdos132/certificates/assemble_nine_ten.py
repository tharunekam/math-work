"""Restore the four verified parts of the 9/10-site proof from immutable same-repository artifacts."""
import argparse
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import shutil
import subprocess
import tarfile
from tempfile import TemporaryDirectory
from zipfile import ZipFile
from w50_inventory import verify_inventory
from restore_traditional_retained_slot import install as install_traditional

REPO = "tharunekam/math-work"
NAMES = ["w50-realized-six-geometry", "w50-early-six-objects",
         "six-index-deps", *(f"six-index-shard-{s}" for s in range(8)),
         "six-index-final", "w50-kept-six-classification"]
REQUIRED = {"w50-realized-six-geometry": "RetainedRootGeometry.olean",
            "w50-early-six-objects": "EarlyGeometryApplied.olean",
            "six-index-deps": "SixForbidden.olean", "six-index-final": "AllSixRootObstructions.olean",
            "w50-kept-six-classification": "RetainedSixClassification.olean"}
REQUIRED.update({f"six-index-shard-{s}": f"SixFShard{s}.olean" for s in range(8)})


def sane(name):
    parts = PurePosixPath(name).parts
    if not parts or PurePosixPath(name).is_absolute() or ".." in parts:
        raise ValueError(f"invalid archive member {name}")
    return Path(*parts)


def digest(path):
    with path.open("rb") as handle:
        return hashlib.file_digest(handle, "sha256").hexdigest()


def unpack_object_tar(archive, dest):
    with subprocess.Popen(["zstd", "-q", "-dc", str(archive)], stdout=subprocess.PIPE) as proc:
        with tarfile.open(fileobj=proc.stdout, mode="r|") as tar:
            for member in tar:
                if member.name in (".", "./") and member.isdir():
                    continue
                filename = dest / sane(member.name)
                if member.isdir():
                    filename.mkdir(parents=True, exist_ok=True)
                    continue
                if not member.isfile():
                    raise ValueError(f"unexpected tar member {member.name}")
                filename.parent.mkdir(parents=True, exist_ok=True)
                with filename.open("xb") as output:
                    shutil.copyfileobj(tar.extractfile(member), output)
        if proc.wait():
            raise ValueError("could not decompress the verified Lean objects")
    verify_inventory(dest)


RETAINED_ORIGINAL = "w50-original-six-interval-universal-kernel"
RETAINED_SLOT = "w50-kept-six-classification"
RETAINED_TRADITIONAL = "w50-git-111-traditional-and-modular"
RETAINED_SOURCES = {
    "RetainedSixClassification": "acbc3890959a2d19766b64cb4519c3d2f07e67aeb5b1783b435ead3cce29d5d1",
    "RetainedSixIsolated": "0a6c1f85b343caf152a7e79d3d05b8ef6f59ef09f0f34798b4984eeb2901f283",
}


def slot(name):
    return RETAINED_SLOT if name in (RETAINED_ORIGINAL, RETAINED_TRADITIONAL) else name


def restore_original_retained(archive, dest):
    if len(set(archive.namelist())) != len(archive.namelist()):
        raise ValueError("duplicate member in compiled closure")
    manifest = json.loads(archive.read("kernel-and-compiled-closure.json"))
    if manifest["roots"] != list(range(5359, 5470)) or set(manifest["grades"]) != set(RETAINED_SOURCES):
        raise ValueError("incomplete checked original retained intervals")
    objects = manifest["imports"]
    imports = dest / "imports"
    imports.mkdir()
    for filename, expected in objects.items():
        if not re.fullmatch(r"[A-Z][A-Za-z0-9]*\.olean(?:\.(?:private|server))?", filename):
            raise ValueError("invalid compiled module name: " + filename)
        if not re.fullmatch(r"[0-9a-f]{64}", expected):
            raise ValueError("invalid compiled module digest: " + filename)
        target = imports / filename
        with archive.open("imports/" + filename) as input_file, target.open("xb") as output:
            shutil.copyfileobj(input_file, output)
        if digest(target) != expected:
            raise ValueError("compiled module digest mismatch: " + filename)
    for module, expected in RETAINED_SOURCES.items():
        filename = module + ".lean"
        source = archive.read("source/" + filename)
        grade = manifest["grades"][module]
        if (hashlib.sha256(source).hexdigest() != expected or grade["source_sha256"] != expected
                or grade["exit"] != 0 or grade["object_sha256"] != objects[module + ".olean"]):
            raise ValueError("unverified retained declaration: " + module)
        if grade != json.loads(archive.read("imports/" + module + ".checked.json")):
            raise ValueError("conflicting retained grade: " + module)
        (imports / filename).write_bytes(source)
    return imports


def restore(record, dest, temp):
    name = record["name"]
    ident = int(record["id"])
    sha = record["digest"].removeprefix("sha256:")
    if not re.fullmatch("[0-9a-f]{64}", sha) or not re.fullmatch("[0-9a-f]{40}", record["source"]):
        raise ValueError(f"missing SHA-256 digest or immutable source for {name}")
    endpoint = f"repos/{REPO}/actions/artifacts/{ident}"
    live = json.loads(subprocess.check_output(["gh", "api", endpoint]))
    if (live["name"] != name or live["expired"] or live["digest"] != "sha256:"+sha
            or live["workflow_run"]["id"] != record["run"]
            or live["workflow_run"]["head_sha"] != record["source"]):
        raise ValueError(f"artifact or source identity mismatch for {name}")
    zipped = temp / "payload.zip"
    with zipped.open("wb") as handle:
        subprocess.run(["gh", "api", endpoint+"/zip"], stdout=handle, check=True)
    if digest(zipped) != sha or zipped.stat().st_size != live["size_in_bytes"]:
        raise ValueError(f"downloaded ZIP bytes differ for {name}")
    dest.mkdir()
    with ZipFile(zipped) as archive:
        if name == RETAINED_TRADITIONAL:
            location = dest / "imports"
            modules, facets = install_traditional(zipped, location, sha)
            print(f"Retained classifier restored with {modules} private sources and {facets} compiled facets", flush=True)
        elif name == RETAINED_ORIGINAL:
            location = restore_original_retained(archive, dest)
        elif name == RETAINED_SLOT:
            for key in archive.namelist():
                if key.endswith("/") or not (key.startswith("imports/") or
                     key in ("transitive-objects.json", "transitive-sha256sums.txt")):
                    continue
                filename = dest / sane(key)
                filename.parent.mkdir(parents=True, exist_ok=True)
                with archive.open(key) as handle, filename.open("xb") as out:
                    shutil.copyfileobj(handle, out)
            subprocess.run(["sha256sum", "--strict", "--quiet", "-c", "transitive-sha256sums.txt"],
                           cwd=dest, check=True)
            location = dest/"imports"
        else:
            candidates = [key for key in archive.namelist() if key.endswith(".tar.zst")]
            if len(candidates) != 1:
                raise ValueError("expected one checked source and object bundle")
            packed = temp/"bundle.tar.zst"
            with archive.open(candidates[0]) as handle, packed.open("wb") as out:
                shutil.copyfileobj(handle, out)
            unpack_object_tar(packed, dest)
            packed.unlink()
            location = dest
    zipped.unlink()
    if not (location/REQUIRED[slot(name)]).is_file():
        raise ValueError(f"missing checked root module for {name}")
    print(f"{name} run={record['run']} commit={record['source']} ZIP={sha}", flush=True)
    return location


def main(path, dest, packet, retained_join=False, eleven_deletion=False, eleven_diameter=False, targets=()):
    release = json.loads(path.read_text())
    names = ["w50-realized-six-geometry", RETAINED_SLOT] if retained_join else NAMES
    records = {slot(r["name"]): r for r in release["artifacts"]}
    if set(records) != set(names) or len(release["artifacts"]) != len(names):
        raise ValueError(f"all {len(names)} distinct checked bundle slots are required")
    dest = dest.resolve()
    dest.mkdir()
    with TemporaryDirectory(dir=dest.parent) as tmp:
        imports = [restore(records[name], dest/name, Path(tmp)) for name in names]
    shared = {}
    for folder in imports:
        for source in folder.rglob("*.lean"):
            module = source.relative_to(folder).as_posix()
            checksum = digest(source)
            if module in shared and shared[module] != checksum:
                raise ValueError(f"inconsistent checked source versions for module {module}")
            shared[module] = checksum
    if not retained_join:
        required_sources = json.loads((packet/"certificates/indexed-six-source-hashes.json").read_text())
        if required_sources["patterns"] != 4835 or len(required_sources["source_sha256"]) != 617:
            raise ValueError("incomplete independent source manifest")
        for filename, sha in required_sources["source_sha256"].items():
            if shared.get(filename) != sha:
                raise ValueError(f"indexed obstruction source mismatch for {filename}")
    env = os.environ.copy()
    mathlib = [str(Path(p).resolve()) for p in env["LEAN_PATH"].split(os.pathsep) if p]
    env["LEAN_PATH"] = os.pathsep.join([str(dest), *map(str, imports), *mathlib])
    public_modules = ("RetainedSixPublicClassification", "RetainedSixPublicIsolated")
    geometry = ("RetainedJoinedGeometry",) if retained_join else ("RetainedRootAssembly", "NineTenComplete")
    modules = public_modules + geometry
    if eleven_deletion or eleven_diameter:
        if retained_join:
            raise ValueError("eleven-site deletion requires the unconditional nine/ten release")
        modules += ("OddRareMass", "ElevenDeletion")
    to_check = [(packet/"finite" if name == "OddRareMass" else packet/"certificates/integration") / (name+".lean") for name in modules]
    if eleven_diameter or targets:
        import sys
        sys.path.insert(0, str(packet/"checks"))
        from order_proof_modules import order
        checked = {Path(key).stem for key in shared if "/" not in key
                   and any((folder / Path(key).with_suffix(".olean")).is_file() for folder in imports)}
        requested = (["ElevenDiameterCore"] if eleven_diameter else []) + list(targets)
        to_check += order(packet, requested, checked | set(modules))
    for input_source in to_check:
        name = input_source.stem
        source = dest/input_source.name
        shutil.copyfile(input_source, source)
        log = dest/(name+".log")
        cmd = ["lean", "-j1", "-o", name+".olean", source.name]
        print("+", *cmd, "\nsource SHA256", digest(source), flush=True)
        with log.open("w") as f:
            status = subprocess.run(cmd, cwd=dest, env=env, stdout=f, stderr=subprocess.STDOUT)
        print(log.read_text(), end="", flush=True)
        status.check_returncode()
        subprocess.run(["python", str(packet/"checks/audit_lean_log.py"), str(source), str(log)], check=True)
        if name == "NineTenComplete":
            for decl in ("classify", "nine_and_ten"):
                if f"'Erdos132.NineTenComplete.{decl}' depends on axioms:" not in log.read_text():
                    raise ValueError("missing final axiom audit")
        print("Lean exit 0", flush=True)
    return [dest, *imports]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("release", "output", "packet"):
        parser.add_argument(name, type=Path)
    parser.add_argument("--retained-join", action="store_true", help="compile the geometric specialization using exactly its two verified bundles")
    parser.add_argument("--eleven-deletion", action="store_true", help="check the eleven-site necessary conditions using the unconditional ten-site theorem")
    parser.add_argument("--eleven-diameter", action="store_true", help="derive the six-site four-distance core for every possible eleven-site exception")
    parser.add_argument("--target", action="append", default=[], help="verify a physical theorem against the restored classification")
    options = parser.parse_args()
    main(options.release, options.output, options.packet.resolve(), options.retained_join, options.eleven_deletion, options.eleven_diameter, options.target)
