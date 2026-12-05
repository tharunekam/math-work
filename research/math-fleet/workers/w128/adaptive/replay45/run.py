"""Replay the exact W128 45-position certificate in Lean 4.33.1, then compose two copies."""
import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import time
import zipfile

from prepare import prepare

HERE = Path(__file__).resolve().parent
ADAPTIVE = HERE.parent
WORKER = ADAPTIVE.parent
ALLOWED = {"propext", "Quot.sound", "Classical.choice"}


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check_axioms(text, names):
    rows = {}
    for name, printed in re.findall(r"'([^']+)' depends on axioms:\s*\[([^]]*)\]", text, re.S):
        if name in names:
            axioms = {a.strip() for a in printed.split(",") if a.strip()}
            if not axioms <= ALLOWED:
                raise ValueError(f"{name} has an unapproved axiom: {axioms}")
            rows[name] = sorted(axioms)
    if set(rows) != set(names):
        raise ValueError(f"The expected declarations were not printed: {names - rows.keys()}")
    return rows


def run(build, results, workers, lean):
    build.mkdir(parents=True, exist_ok=True)
    results.mkdir(parents=True, exist_ok=True)
    logs = results / "modules"
    logs.mkdir(exist_ok=True)
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    if "version 4.33.1," not in version or "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" not in version:
        raise ValueError(f"Unexpected Lean toolchain: {version}")
    (results / "lean.txt").write_text(version + "\n")
    env = os.environ.copy()
    env["LEAN_PATH"] = str(build)
    source_hashes = {}
    groups = {}
    manifest = prepare(build / "sources")
    archived_source = HERE / "lean-sources.zip"
    with zipfile.ZipFile(archived_source) as z:
        archived_manifest = json.loads(z.read("manifest.json"))
        if archived_manifest != manifest:
            raise ValueError("The committed source manifest differs from independently generated output")
        if set(z.namelist()) != {"manifest.json", *manifest["generated_sha256"]}:
            raise ValueError("Unexpected files in the Lean source archive")
        for name,digest in manifest["generated_sha256"].items():
            if hashlib.sha256(z.read(name)).hexdigest() != digest:
                raise ValueError(f"Unexpected archived source bytes for {name}")
    (results / "generated-manifest.json").write_text(json.dumps(manifest, indent=2)+"\n")

    prior = json.loads((ADAPTIVE / "VERIFIED_51.json").read_text())
    for relative, digest in prior["sources"].items():
        if sha(ADAPTIVE / relative) != digest:
            raise ValueError(f"Prior checked source changed: {relative}")
    for name, digest in prior["prerequisites"].items():
        source = WORKER / name
        source = source if source.is_file() else WORKER / "cert" / name
        if sha(source) != digest:
            raise ValueError(f"Prior prerequisite changed: {name}")

    def compile_one(source):
        name = source.stem
        output = build / (name + ".olean")
        log = logs / (name + ".log")
        start = time.monotonic()
        with log.open("w") as stream:
            process = subprocess.run([lean, "-j1", "-o", str(output), str(source)], stdout=stream,
                                     stderr=subprocess.STDOUT, env=env, cwd=source.parent, timeout=1200)
        text = log.read_text()
        if process.returncode != 0 or not output.is_file():
            print(text[-3500:], flush=True)
            raise RuntimeError(f"{name}: Lean exit {process.returncode}")
        return {"module":name, "source_sha256":sha(source), "seconds":round(time.monotonic()-start,2)}

    def add(record):
        source_hashes[record["module"]] = record["source_sha256"]
        with (results / "progress.jsonl").open("a") as stream:
            stream.write(json.dumps(record)+"\n")

    def one(source):
        record = compile_one(source)
        add(record)
        print(f"{record['module']} passed in {record['seconds']} seconds",flush=True)

    def batch(label,sources):
        start = time.monotonic()
        with ThreadPoolExecutor(max_workers=workers) as pool:
            futures = {pool.submit(compile_one, source):source.stem for source in sources}
            completed = 0
            for future in as_completed(futures):
                add(future.result())
                completed += 1
                if completed == len(sources) or completed % 8 == 0:
                    print(f"{label}: {completed}/{len(sources)} modules passed",flush=True)
        groups[label] = {"count":len(sources),"seconds":round(time.monotonic()-start,2)}

    for name in ["IntervalSearch","SpanBounds","Verified18","WindowBound90"]:
        one(WORKER / (name+".lean"))
    one(WORKER / "cert/PackingCheck.lean")
    batch("checked short intervals",[WORKER/"cert/Certified24.lean",WORKER/"cert/Certified30.lean"])
    for name in ["AffineCover","FastCover","VerifiedBank","ShardedCover"]:
        one(ADAPTIVE / (name+".lean"))
    batch("32-position certificate", sorted((ADAPTIVE/"Compact32").glob("Compact32Part*.lean")))
    one(ADAPTIVE/"Compact32/Compact32.lean")
    one(ADAPTIVE/"Dual32.lean")
    check_axioms((logs/"Dual32.log").read_text(), {"FourTermInterval.AffineCover.Dual32.upperBound"})
    sources = build / "sources"
    batch("45-position certificate", [sources/(m+".lean") for m in manifest["parts"]])
    one(sources/"AdaptiveSharp45.lean")
    one(HERE/"Upper48.lean")
    names = {"FourTermInterval.AffineCover.AdaptiveUpper48.width45",
             "FourTermInterval.AffineCover.AdaptiveUpper48.width90"}
    verdict = {
        "scope":"Unconditional 4-AP-free natural counts: at most 24 in 45 positions and 48 in 90 positions.",
        "lean":version, "worker_commit":os.environ.get("GITHUB_SHA"),"run_id":os.environ.get("GITHUB_RUN_ID"),
        "run_attempt":os.environ.get("GITHUB_RUN_ATTEMPT"),"source_archive_sha256":sha(archived_source),
        "integer_tree_sha256":manifest["tree_sha256"],"integer_replay":manifest["integer_replay"],
        "groups":groups, "axioms":check_axioms((logs/"Upper48.log").read_text(),names),
        "source_sha256":source_hashes,
    }
    (results/"verified.json").write_text(json.dumps(verdict,indent=2)+"\n")
    print(json.dumps(verdict["axioms"]),flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("--build",type=Path,required=True)
    p.add_argument("--results",type=Path,required=True)
    p.add_argument("--lean",default="lean")
    p.add_argument("--workers",type=int,default=3)
    opts=p.parse_args()
    if opts.workers<1:
        raise ValueError("workers must be positive")
    run(opts.build.resolve(),opts.results.resolve(),opts.workers,opts.lean)
