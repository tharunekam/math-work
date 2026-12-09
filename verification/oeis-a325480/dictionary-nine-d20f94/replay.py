"""Compile one seed's original width-36 dictionaries and independently replay each kernel object."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone
import gzip
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tarfile
import time

HERE = Path(__file__).resolve().parent
COFACTORS = {
    "Owner36CofactorSound": "0b1d06ebcb4787f9c8c5a85e5162004cd1d4c1a0bc5feee5786f5ee5c016f01d",
    "Owner36CofactorPhase": "8a7213fb236a576ab74af41cda0efeded275b1c7856edfb015d45f5d6de0d052",
    "Owner36CofactorRows": "1946168def4a1f3dd8d807aa1b9c23c725c6c4a99146b961e01f784b127a9f28",
    "Owner36CofactorEvaluation": "ade067507724214d353be003cd9dfbdd5ebba37ae49deda27f68e1afff2f1789",
    "Owner36CofactorCertificates": "574ed027b11d5c4649c5796923265eff6874aa906f9fa9404f28ebc8b408df2d",
    "Owner36CofactorOracle": "7a7580c1ff22cf5938565fdada908c3f5bfa5eb072c4d88659f1ce4970aac5bc",
}
ORACLE_ARCHIVE = "db7fbb25e72ebc451314f4c4bb2d99a0cdce1242b334b740a2c76f51a3f21b56"
LEAN_COMMIT = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
APPROVED = {"propext", "Classical.choice", "Quot.sound"}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(path):
    with path.open("rb") as data:
        return hashlib.file_digest(data, "sha256").hexdigest()


def write_json(path, value):
    path.write_text(json.dumps(value, indent=2) + "\n", encoding="utf-8")


def unpack_selected(archive, expected, destination, full_manifest):
    seen = set()
    with tarfile.open(archive, "r:gz") as src:
        for member in src:
            if not member.isfile():
                continue
            filename = member.name
            module = filename.removesuffix(".lean")
            if module not in expected and not full_manifest:
                continue
            require(re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*\.lean", filename), "Unexpected module path")
            require(module in expected and module not in seen, "Unexpected or repeated module " + module)
            data = src.extractfile(member).read()
            require(hashlib.sha256(data).hexdigest() == expected[module], "Source hash differs: " + module)
            (destination / filename).write_bytes(data)
            seen.add(module)
    require(seen == set(expected), "Incomplete source archive")


def check_seed_inputs(canonical, pins, dest):
    stem = f"adaptive-seed-{pins['seed']}"
    manifest_path = canonical / (stem + ".json")
    archive = canonical / (stem + ".tar.gz")
    require(digest(manifest_path) == pins["manifest_sha256"], "Manifest SHA-256 differs")
    manifest = json.loads(manifest_path.read_bytes())
    require(manifest["seed"] == pins["seed"] and manifest["nodes"] == pins["nodes"], "Wrong seed or node count")
    require(digest(archive) == pins["canonical_gzip_sha256"] == manifest["archive_sha256"], "Compressed archive SHA-256 differs")
    with gzip.open(archive, "rb") as raw:
        require(hashlib.file_digest(raw, "sha256").hexdigest() == pins["uncompressed_tar_sha256"], "Tar stream SHA-256 differs")
    groups = manifest["groups"]
    require(len(groups) == pins["groups"] and sum(g["nodes"] for g in groups) == pins["nodes"], "Group/node totals differ")
    require(len(manifest["modules"]) == pins["source_files"] == 2 * len(groups) + 1, "Wrong module count")
    expected_data = [g["data"] for g in groups]
    require(len(set(expected_data)) == len(groups) and all(m.endswith("Data") for m in expected_data), "Invalid dictionary module list")
    unpack_selected(archive, manifest["modules"], dest, True)
    return manifest


def native_module(module, source_hash, build, raw, lean, checker, env, tool_info):
    source = build / (module + ".lean")
    require(digest(source) == source_hash, "Changed compiler input " + module)
    direct = {}
    for name in re.findall(r"^import ([A-Za-z0-9_.]+)\s*$", source.read_text(), re.M):
        rel = Path(*name.split(".")).with_suffix(".olean")
        obj = build / rel
        if not obj.is_file():
            obj = tool_info["core_lib"] / rel
        direct[name] = digest(obj)
    record = {"module": module, "source_sha256": source_hash, "direct_import_sha256": direct, "stages": []}
    destination = raw / (module + ".json")
    obj = build / (module + ".olean")
    stages = [
        ("compiler", [lean, "--root=.", "-j1", "-M2600", "-DElab.async=false", "-DwarningAsError=true", "-o", obj.name, source.name]),
        ("kernel", [checker, "-v", module]),
    ]
    for name, argv in stages:
        start = time.monotonic()
        stamp = datetime.now(timezone.utc).isoformat()
        log = raw / (module + "." + name + ".log")
        with log.open("wb") as output:
            proc = subprocess.run(argv, cwd=build, env=env, stdout=output, stderr=subprocess.STDOUT)
        text = log.read_text(errors="replace")
        record["stages"].append({"stage": name, "argv": [Path(argv[0]).name, *argv[1:]],
                                 "utc": stamp, "seconds": round(time.monotonic() - start, 3),
                                 "exit": proc.returncode, "log_sha256": digest(log)})
        write_json(destination, record)
        print(module, name, proc.returncode, record["stages"][-1]["seconds"], flush=True)
        require(proc.returncode == 0 and "sorryAx" not in text, f"{module} {name}: {text[-1200:]}")
        if name == "kernel":
            require(text.strip() == "replaying " + module, "Unexpected kernel replay output for " + module)
    record["object_sha256"] = digest(obj)
    record["complete"] = True
    write_json(destination, record)
    return record


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("seed", type=int, choices=range(26, 35))
    parser.add_argument("canonical", type=Path)
    parser.add_argument("cofactor_archive", type=Path)
    parser.add_argument("work", type=Path)
    parser.add_argument("--jobs", type=int, choices=range(1, 9), default=2)
    parser.add_argument("--indices", nargs="+", type=int, help="check a specified subset for a local pilot")
    args = parser.parse_args()
    work = args.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    build, raw = work / "build", work / "raw"
    build.mkdir()
    raw.mkdir()
    pins = next(p for p in json.loads((HERE / "nine-pins.json").read_bytes())["seeds"] if p["seed"] == args.seed)
    manifest = check_seed_inputs(args.canonical, pins, build)
    require(digest(args.cofactor_archive) == ORACLE_ARCHIVE, "Original cofactor checkpoint SHA-256 differs")
    unpack_selected(args.cofactor_archive, COFACTORS, build, False)
    lean = shutil.which("lean")
    checker = shutil.which("leanchecker")
    require(lean and checker, "Pinned Lean and leanchecker must be on PATH")
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    require("4.33.1" in version and LEAN_COMMIT in version, "Incorrect upstream Lean release")
    prefix = Path(subprocess.check_output([lean, "--print-prefix"], text=True).strip())
    tool_info = {"core_lib": prefix / "lib" / "lean"}
    env = dict(os.environ, LEAN_PATH=str(build), LEAN_NUM_THREADS="1", MALLOC_ARENA_MAX="1")
    def run(module, expected):
        return native_module(module, expected, build, raw, lean, checker, env, tool_info)

    for name, sha in COFACTORS.items():
        run(name, sha)
    groups = manifest["groups"]
    indices = list(range(len(groups))) if args.indices is None else args.indices
    require(len(set(indices)) == len(indices) and all(0 <= i < len(groups) for i in indices), "Invalid or repeated group")
    data_modules = [groups[i]["data"] for i in indices]
    with ThreadPoolExecutor(args.jobs) as pool:
        records = list(pool.map(lambda m: run(m, manifest["modules"][m]), data_modules))
    tag = hashlib.sha256(",".join(map(str, indices)).encode()).hexdigest()[:8]
    audit = f"Owner36DictionaryAudit{args.seed}_{tag}"
    claims = [m.removesuffix("Data") + ".Owner36FullChecks.allAuthentic" for m in data_modules]
    source = build / (audit + ".lean")
    source.write_text("\n".join(["import " + m for m in data_modules] + [""] + ["#print axioms " + n for n in claims]) + "\n")
    run(audit, digest(source))
    audit_output = (raw / (audit + ".compiler.log")).read_text()
    rows = re.findall(r"'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", audit_output)
    require([n for n, _ in rows] == claims, "Axiom report does not cover the exact declarations in order")
    axioms = {n: [v.strip() for v in values.split(",") if v.strip()] for n, values in rows}
    require(all(set(a) <= APPROVED for a in axioms.values()), "Unapproved axiom")
    summary = {"seed": args.seed, "scope": "original dictionary allAuthentic declarations", "pins": pins,
               "groups": indices, "data_nodes": sum(groups[i]["nodes"] for i in indices),
               "all_groups": len(indices) == len(groups), "dictionary_objects": {r["module"]:r["object_sha256"] for r in records},
               "axioms": axioms, "cofactor_archive_sha256": ORACLE_ARCHIVE, "toolchain": version,
               "compiler_sha256": digest(Path(lean)), "kernel_checker_sha256": digest(Path(checker))}
    write_json(work / "summary.json", summary)
    print(f"Seed {args.seed}: verified {len(claims)} dictionaries across {summary['data_nodes']} tree nodes.", flush=True)


if __name__ == "__main__":
    main()
