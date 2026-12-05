"""Replay W114's immutable 47 inventory and the initial 43 row with Lean 4.33.1.

Each kernel-mode theorem decides both the prices and the complete ordered list
of children. This numeric checker is independent of the canonical Derives
bridge. The source of the classifier retains W114's upstream attribution.
"""
import argparse
import concurrent.futures
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import time

WORKER = Path(__file__).resolve().parent
W114 = "65636a5254d440b7e5af90fe02a3531c0cb5b653"
RUN = Path("research/math-fleet/workers/w114/runs/20261205-erdos1052-43-certificate/numerical")
CATALOGUE = RUN / "hosted-evidence/47-boundaries/positive.jsonl.gz"
ROOT = RUN / "root-and-four-closed-children.json"
GZIP_BLOB = "7942d5a1596d940563df5e39507669be70f31721"
ROOT_BLOB = "ba21e52a2d5c7a0ef4aee9cd9ae2134de20438b9"
NAMESPACE = "MathFleet.W406.PositiveNative"

WRAPPERS = """
def pricedRow (level b c D : Nat) (xs : List Nat) (p : Prices) (expected : List Child) : Bool :=
  decide (0 < level) && check isComp b c D xs p &&
    decide (children isComp b c D xs p.cutoff = expected)

def terminalRow (level c D : Nat) (xs : List Nat) : Bool :=
  decide (0 < level ∧ 2 * (3^(c+1) * xs.prod) ≤ D)

end MathFleet.W406.PositiveNative
"""

def checked_bytes(path, expected_blob):
    data = path.read_bytes()
    header = f"blob {len(data)}\0".encode()
    actual = hashlib.sha1(header + data).hexdigest()
    if actual != expected_blob:
        raise ValueError(f"unexpected Git blob at {path}: {actual}")
    return data

def natural(value):
    value = int(value)
    if value < 0:
        raise ValueError("negative certificate integer")
    return str(value)

def factors(values):
    return "[" + ",".join(map(natural, values)) + "]"

def child(state):
    return "(" + ",".join([*(natural(state[k]) for k in ("b", "c", "D")), factors(state["X"])]) + ")"

def proposition(row):
    state, witness = row["state"], row["witness"]
    level, b, c, scale = (natural(state[k]) for k in ("level", "b", "c", "D"))
    xs = factors(state["X"])
    children = witness["children"]
    if witness.get("terminal"):
        if children:
            raise ValueError("terminal state has children")
        return f"terminalRow {level} {c} {scale} {xs}"
    if any(int(edge["level"]) + 1 != int(level) for edge in children):
        raise ValueError("child does not decrease the level by one")
    prices = "⟨" + ",".join([*(natural(witness[k]) for k in ("z", "H", "e", "scale", "rate")),
                            factors(witness["costs"])]) + "⟩"
    expected = "[" + ",".join(map(child, children)) + "]"
    return f"pricedRow {level} {b} {c} {scale} {xs} {prices} {expected}"

def run_lean(root, results, name, *args):
    cmd = ["lean", "-j1", "-M", "2500", "-DwarningAsError=true", "--root=" + str(root), *map(str, args)]
    start = time.monotonic()
    with (results / (name + ".log")).open("w") as out:
        rc = subprocess.run(cmd, cwd=root, env={**os.environ, "LEAN_PATH": str(root)}, stdout=out,
                            stderr=subprocess.STDOUT, check=False).returncode
    receipt = {"command": cmd, "exit_status": rc, "elapsed_seconds": round(time.monotonic() - start, 3)}
    (results / (name + ".json")).write_text(json.dumps(receipt, indent=2) + "\n")
    if rc:
        raise RuntimeError(f"{name} failed: {(results / (name + '.log')).read_text()[-4000:]}")
    return receipt

def stage(root, results):
    src = root / "MathFleet/W406"
    src.mkdir(parents=True, exist_ok=True)
    for name in ("ProofSort", "SortAgreement", "PositiveNat", "CatalogueCore"):
        dest = src / (name + ".lean")
        if name == "CatalogueCore":
            original = (WORKER / "PositiveSamples.lean").read_text()
            marker = "private def factors47"
            if original.count(marker) != 1:
                raise ValueError("cannot isolate the credited W114 classifier")
            dest.write_text(original.partition(marker)[0].rstrip() + "\n" + WRAPPERS)
        else:
            shutil.copyfile(WORKER / dest.name, dest)
        args = ["-o", dest.with_suffix(".olean"), dest]
        run_lean(root, results, "module-" + name, *args)
    environment = root / "SortAxioms.lean"
    environment.write_text("import MathFleet.W406.SortAgreement\n"
                           "#print axioms MathFleet.W406.ProofSort.sort_key_eq_mergeSort\n")
    run_lean(root, results, "sort-axioms", environment)

def check_group(root, results, index, rows, kernel):
    mode = "kernel" if kernel else "replay"
    name = f"{mode}-{index:03d}"
    path = root / (name.replace("-", "_") + ".lean")
    source = ["import MathFleet.W406.CatalogueCore", f"open {NAMESPACE}", "set_option maxRecDepth 131072",
              "set_option maxHeartbeats 100000000", "namespace Catalogue"]
    for number, expression in rows:
        if kernel:
            decl = f"row_{number:05d}"
            source += [f"theorem {decl} : {expression} = true := by decide +kernel", f"#print axioms {decl}"]
        else:
            source += [f"#eval (do unless ({expression}) do throw (IO.userError \"rejected row {number}\") : IO Unit)"]
    source.append("end Catalogue")
    path.write_text("\n".join(source) + "\n")
    run_lean(root, results, name, path)
    if kernel:
        log = (results / (name + ".log")).read_text().splitlines()
        for number, _ in rows:
            declaration = f"'Catalogue.row_{number:05d}' does not depend on any axioms"
            if declaration not in log:
                raise ValueError(f"missing empty axiom report for row {number}")
    return len(rows)

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("evidence", type=Path, help="Checkout of math-work at the pinned W114 commit")
    parser.add_argument("work", type=Path, help="A dedicated directory for generated modules and results")
    parser.add_argument("--kernel", action="store_true", help="Additionally prove every selected row with decide +kernel")
    parser.add_argument("--workers", type=int, default=2)
    parser.add_argument("--chunk-size", type=int, default=32)
    parser.add_argument("--shard", type=int, default=0)
    parser.add_argument("--shards", type=int, default=1)
    args = parser.parse_args()
    if not 0 <= args.shard < args.shards or min(args.workers, args.chunk_size) <= 0:
        parser.error("invalid shard, number of workers, or chunk size")
    root = args.work.resolve()
    results = root / "results"
    results.mkdir(parents=True, exist_ok=True)
    evidence = args.evidence.resolve()
    rev = subprocess.check_output(["git", "-C", str(evidence), "rev-parse", "HEAD"], text=True).strip()
    if rev != W114:
        raise ValueError(f"unexpected W114 revision {rev}")
    compiler = subprocess.check_output(["lean", "--version"], text=True).strip()
    if "version 4.33.1," not in compiler or "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" not in compiler:
        raise ValueError(f"unexpected compiler {compiler}")
    packed = checked_bytes(evidence / CATALOGUE, GZIP_BLOB)
    catalogue = [json.loads(line) for line in gzip.decompress(packed).splitlines()]
    initial = json.loads(checked_bytes(evidence / ROOT, ROOT_BLOB))["root"]
    terminal = sum(row["witness"].get("terminal", False) for row in catalogue)
    edges = sum(len(row["witness"]["children"]) for row in catalogue)
    if (len(catalogue), terminal, edges) != (3972, 705, 8929):
        raise ValueError("unexpected 47-subtree inventory")
    rows = [(i, proposition(r)) for i, r in enumerate([initial, *catalogue]) if i % args.shards == args.shard]
    summary = {"lean": compiler, "w114_commit": W114, "catalogue_blob": GZIP_BLOB, "initial_blob": ROOT_BLOB,
               "catalogue_rows": 3972, "catalogue_priced": 3267, "catalogue_terminal": 705,
               "catalogue_edges": 8929, "initial_43_edges": 6, "selected": len(rows),
               "shard": args.shard, "shards": args.shards, "source_sha256": {}, "completed": {}}
    for filename in ("ProofSort.lean", "SortAgreement.lean", "PositiveNat.lean", "PositiveSamples.lean", "catalogue.py"):
        summary["source_sha256"][filename] = hashlib.sha256((WORKER / filename).read_bytes()).hexdigest()
    stage(root, results)
    groups = [rows[i:i+args.chunk_size] for i in range(0, len(rows), args.chunk_size)]
    for kernel in ([False, True] if args.kernel else [False]):
        mode = "kernel" if kernel else "replay"
        with concurrent.futures.ThreadPoolExecutor(max_workers=args.workers) as pool:
            jobs = [pool.submit(check_group, root, results, i, group, kernel) for i, group in enumerate(groups)]
            done = sum(job.result() for job in jobs)
        summary["completed"][mode] = done
        (results / "catalogue.json").write_text(json.dumps(summary, indent=2) + "\n")
        print(f"{mode} accepted {done} rows", flush=True)

if __name__ == "__main__":
    main()
