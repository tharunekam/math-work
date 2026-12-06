"""Reuse only native certificates whose exact source, compiler and compiled dependencies agree."""
import argparse
import hashlib
import json
from pathlib import Path, PurePosixPath
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile
import zipfile

from prepare_development import CANONICAL, REQUEST
from stage_boundaries import CORE_SHA256, LEAN_COMMIT, file_digest

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from prepare_registered_forest import verify as verify_forest

PURE_HELPERS = {f"MathFleet/W406/{name}.olean" for name in ("ProofSort", "PositiveNat", "ArchivedNat", "CatalogueCore")}
PURE_CORE = "MathFleet/W114/ZeroThree.olean"
FACT_RECEIPT = HERE.parent / "receipts/forest-facts-47564182608-1.json"


def module_path(name):
    return name.replace(".", "/") + ".olean"


def source_path(olean):
    return str(PurePosixPath(olean).with_suffix(".lean"))


def unpack_fact_package(archive, destination):
    published = json.loads(FACT_RECEIPT.read_text())
    expected = published["artifact_sha256"].removeprefix("sha256:")
    if published["artifact_id"] != 15952247119 or file_digest(archive) != expected:
        raise ValueError("The historical fact archive differs from its original GitHub receipt")
    with zipfile.ZipFile(archive) as outer, outer.open("w406-forest.tar.gz") as bundle:
        with tarfile.open(fileobj=bundle, mode="r|gz") as contents:
            for part in contents:
                if not part.isfile():
                    continue
                relative = PurePosixPath(part.name)
                if relative.is_absolute() or ".." in relative.parts or relative.parts[0] not in {"modules", "results"}:
                    raise ValueError("Invalid member in historical fact archive")
                path = destination / relative
                path.parent.mkdir(parents=True, exist_ok=True)
                with path.open("wb") as output:
                    shutil.copyfileobj(contents.extractfile(part), output)
    manifest, facts = verify_forest(destination, FACT_RECEIPT)
    return published, manifest["source_sha256"], facts


def restore(source_root, formal, evidence, first_receipt, results, reflection_cache, fact_archive):
    request_path = evidence / REQUEST
    request = json.loads(request_path.read_text())
    first = json.loads(first_receipt.read_text())
    lean = subprocess.check_output(["lean", "--version"], cwd=formal, text=True).strip()
    if (first.get("exit") != 0 or first.get("canonical") != CANONICAL
            or first.get("lean") != lean or LEAN_COMMIT not in lean):
        raise ValueError("The current native environment differs from the successful dependency build")
    lib = formal / ".lake/build/lib/lean"
    selected = {module_path(row["name"]): row["name"] for row in request["modules"]}
    satisfied = {}
    imports = {}
    skipped = []

    # Read actual current compiled hashes only after matching each source to its
    # strict native build. These names are the entire allowed cache boundary.
    for row in first["modules"]:
        olean = module_path(row["name"])
        if olean not in PURE_HELPERS | {PURE_CORE}:
            continue
        source = source_root / source_path(olean)
        compiled = lib / olean
        if source.is_file() and compiled.is_file() and file_digest(source) == row["sha256"]:
            imports[olean] = file_digest(compiled)
            if olean in selected:
                satisfied[olean] = {"mode": "fresh_dependency", "source_sha256": row["sha256"],
                                    "olean_sha256": imports[olean]}

    def install(olean, cached_file, source_sha, compiled_sha, artifact):
        if olean not in selected:
            return
        if (olean in satisfied or ".." in PurePosixPath(olean).parts
                or not re.fullmatch(r"MathFleet/[A-Za-z0-9_/]+\.olean", olean)):
            raise ValueError("Duplicate or invalid compiled module path")
        source = source_root / source_path(olean)
        if file_digest(source) != source_sha or file_digest(cached_file) != compiled_sha:
            raise ValueError("Cached module or staged source changed: " + olean)
        target = lib / olean
        target.parent.mkdir(exist_ok=True, parents=True)
        shutil.copyfile(cached_file, target)
        if file_digest(target) != compiled_sha:
            raise ValueError("Installed module hash mismatch: " + olean)
        satisfied[olean] = {"mode": "native_artifact", "artifact_id": artifact,
                            "source_sha256": source_sha, "olean_sha256": compiled_sha}

    if fact_archive:
        with tempfile.TemporaryDirectory() as temp:
            package = Path(temp)
            proof, source_hashes, facts = unpack_fact_package(fact_archive, package)
            matches = proof["lean"] == lean and all(imports.get(p) == proof["olean_sha256"][p] for p in PURE_HELPERS)
            if matches:
                for olean in sorted(facts):
                    install(olean, package / "modules" / olean, source_hashes[source_path(olean)],
                            proof["olean_sha256"][olean], proof["artifact_id"])
            else:
                skipped.append({"artifact": proof["artifact_id"], "reason": "Different compiler or checked numeric dependencies; rebuild from source"})

    if reflection_cache:
        boundary = json.loads((source_root / "boundary-source-manifest.json").read_text())
        for record in boundary["artifacts"]:
            if record["kind"] not in {"pilot", "reflection", "priority"}:
                continue
            cache = reflection_cache / str(record["artifact_id"])
            hashes = record["cached_oleans"]
            matches = (record["lean_version"] == lean
                       and imports.get(PURE_CORE) == hashes.get(PURE_CORE)
                       and imports.get(PURE_CORE) is not None
                       and file_digest(source_root / source_path(PURE_CORE)) == CORE_SHA256)
            if not matches:
                skipped.append({"artifact": record["artifact_id"], "reason": "Different compiler or checked zero core; rebuild from source"})
                continue
            for olean in sorted(hashes):
                if olean == PURE_CORE:
                    continue
                install(olean, cache / olean, record["sources"][source_path(olean)],
                        hashes[olean], record["artifact_id"])

    remaining = [row for row in request["modules"] if module_path(row["name"]) not in satisfied]
    before = file_digest(request_path)
    request["modules"] = remaining
    request_path.write_text(json.dumps(request, indent=2) + "\n")
    result = {"lean": lean, "canonical": CANONICAL, "first_native_receipt": file_digest(first_receipt),
              "request_before_sha256": before, "request_after_sha256": file_digest(request_path),
              "retained_from_native_evidence": satisfied, "compiled_dependency_hashes": imports,
              "cache_misses": skipped, "remaining_fresh_modules": [m["name"] for m in remaining]}
    results.write_text(json.dumps(result, indent=2) + "\n")
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("module_root", type=Path)
    parser.add_argument("formal", type=Path)
    parser.add_argument("evidence", type=Path)
    parser.add_argument("first_native_receipt", type=Path,
                        help="Successful original W114 development receipt for the five pure cached dependency modules")
    parser.add_argument("receipt", type=Path)
    parser.add_argument("--reflection-cache", type=Path)
    parser.add_argument("--fact-archive", type=Path)
    args = parser.parse_args()
    receipt = restore(args.module_root, args.formal, args.evidence, args.first_native_receipt,
                      args.receipt, args.reflection_cache, args.fact_archive)
    print(json.dumps({"retained_modules": len(receipt["retained_from_native_evidence"]),
                      "fresh_modules": len(receipt["remaining_fresh_modules"]),
                      "cache_misses": receipt["cache_misses"]}, indent=2))
