"""Build importable native .oleans for the 3,973 previously kernel-verified facts.

The 125 historical proof files reproduce W406 run 47545736469 exactly.  This
stage packages them under the namespace-isolated evaluator used in the full
canonical 47-subtree proof.  The original run archived stdout without oleans.
"""
import argparse
import concurrent.futures
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import time

from catalogue import W114
from render_positive_forest import DIRECTORY, WIDTH, render
from stage_forest import SOURCE, stage

ARCHIVE = "529b1226143edebb9519ae4192e35a5803e28f88"
LEAN = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"

def digest(data):
    return hashlib.sha256(data).hexdigest()

def version(checkout):
    return subprocess.check_output(["git", "-C", str(checkout), "rev-parse", "HEAD"], text=True).strip()

def write_json(path, value):
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")

def run(root, results, relative, numbers=()):
    src = root / relative
    target = src.with_suffix(".olean")
    cmd = ["lean", "-j1", "-M", "2500", "-DwarningAsError=true", "--root=" + str(root), "-o", str(target), str(src)]
    start = time.monotonic()
    p = subprocess.run(cmd, cwd=root, env={**os.environ, "LEAN_PATH": str(root)},
                       capture_output=True, text=True, check=False)
    label = src.stem
    (results / (label + ".stdout")).write_text(p.stdout)
    (results / (label + ".stderr")).write_text(p.stderr)
    receipt = {"command": cmd, "exit": p.returncode, "elapsed_seconds": round(time.monotonic() - start, 3),
               "source_sha256": digest(src.read_bytes())}
    write_json(results / (label + ".json"), receipt)
    if p.returncode:
        raise RuntimeError(f"{relative} failed: {(p.stdout + p.stderr)[-6000:]}")
    if numbers:
        actual = p.stdout.strip().splitlines()
        expected = [f"'Catalogue.row_{n:05d}' does not depend on any axioms" for n in numbers]
        if actual != expected:
            raise ValueError(f"unexpected axiom audit for {relative}")
    receipt["olean_sha256"] = digest(target.read_bytes())
    write_json(results / (label + ".json"), receipt)
    return relative, receipt["olean_sha256"]

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("archive", type=Path)
    p.add_argument("w114", type=Path)
    p.add_argument("root", type=Path)
    p.add_argument("results", type=Path)
    args = p.parse_args()
    root, results = args.root.resolve(), args.results.resolve()
    root.mkdir(exist_ok=True, parents=True)
    results.mkdir(exist_ok=True, parents=True)
    if version(args.archive) != ARCHIVE or version(args.w114) != W114:
        raise ValueError("wrong archival source commit")
    lean = subprocess.check_output(["lean", "--version"], text=True).strip()
    if "version 4.33.1," not in lean or LEAN not in lean:
        raise ValueError(f"wrong Lean: {lean}")
    sources = stage(args.archive, args.w114, root)
    for mod in ("ProofSort", "PositiveNat"):
        relative = f"MathFleet/W406/{mod}.lean"
        shutil.copyfile(SOURCE / (mod + ".lean"), root / relative)
        sources[relative] = (root / relative).read_text()
    generated, counts = render(args.w114)
    graph = {}
    for name, body in generated.items():
        relative = DIRECTORY / (name + ".lean")
        path = root / relative
        path.parent.mkdir(exist_ok=True, parents=True)
        path.write_text(body)
        graph[str(relative)] = digest(body.encode())
    expected = json.loads((SOURCE / "receipts/forest47-postorder-sources.json").read_text())
    if {"counts": counts, "source_sha256": graph} != expected:
        raise ValueError("Python source generation differs from the independent manifest")
    write_json(results / "generated.json", expected)
    hashes = {}
    for mod in ("ProofSort", "PositiveNat", "ArchivedNat", "CatalogueCore"):
        relative, value = run(root, results, f"MathFleet/W406/{mod}.lean")
        hashes[relative] = value
    count = counts["historical_numeric_proofs"]
    with concurrent.futures.ThreadPoolExecutor(max_workers=2) as pool:
        futures = []
        for first in range(0, count, WIDTH):
            relative = str(DIRECTORY / f"Facts{first // WIDTH:03d}.lean")
            futures.append(pool.submit(run, root, results, relative, range(first, min(first + WIDTH, count))))
        for future in concurrent.futures.as_completed(futures):
            relative, value = future.result()
            hashes[relative] = value
    receipt = {"run": os.environ.get("GITHUB_RUN_ID"), "source_commit": os.environ.get("GITHUB_SHA"),
               "lean": lean, "w114": W114, "evaluator_source": ARCHIVE,
               "historical_native_run": 47545736469, "counts": counts,
               "bridge_source_sha256": {p: digest(s.encode()) for p, s in sources.items()},
               "olean_sha256": {str(Path(k).with_suffix(".olean")): v for k, v in hashes.items()}}
    write_json(results / "native-package.json", receipt)
    print(f"Accepted {count} distinct empty-axiom facts and built {len(hashes)} importable modules", flush=True)

if __name__ == "__main__":
    main()
