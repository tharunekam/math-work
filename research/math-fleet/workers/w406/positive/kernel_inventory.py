"""Prove every W114 positive inventory row in bounded Lean kernel processes.

The independent theorem for each row checks its prices and exact children.
A group that fails is bisected. A row is counted only after Lean exits zero
and prints an empty axiom report for the named declaration.
"""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import subprocess
import time

from catalogue import CATALOGUE, GZIP_BLOB, ROOT, ROOT_BLOB, W114, checked_bytes, proposition

MODULES = {
    "ProofSort": "81ae8d04c19768fc00ef03097fbf7857d5f65aba7a5f02aecf3baaca2b67fef6",
    "PositiveNat": "061cefd6c148285409f4d8c49ff52e58fd47891c51a2f8343be012ef45c521ae",
    "CatalogueCore": "87d7ed38b40dc39f0e5ad98839e64763604585d89c6f0761f5bf37b5125645a8",
}
COMPACT_PROOF_SORT = "12579e06d13c34e0f3ddc92204cb0a7fba2706a3758c335490ea5f28c4466a1c"
MINIMAL_MODULES = {
    "ProofSort": "2bbfee138c619fb62c3b59952d37b932b67b75551e1dfc1b8fadba6bad8d2f68",
    "PositiveNat": "1220d7344bf6e487adaa3b7058d7ca37720bd21c939282ae10a48fff7e4c0233",
    "CatalogueCore": "5ca3337a7ea7f76e6af764e3f812e694f6b17901483155bd7b6cfabf6aa24917"
}
COMPILER = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"

def digest(data):
    return hashlib.sha256(data).hexdigest()

def write_json(path, body):
    temporary = path.with_suffix(".tmp")
    temporary.write_text(json.dumps(body, indent=2) + "\n")
    temporary.replace(path)

def source_for(rows, minimal=False):
    lines = ["import MathFleet.W406.CatalogueCore", "open MathFleet.W406.PositiveNative",
             "namespace W406Inventory", "set_option maxRecDepth 131072", "set_option maxHeartbeats 100000000"]
    if minimal:
        lines.insert(0, "prelude")
    for number, expression in rows:
        name = f"row_{number:05d}"
        lines.append(f"theorem {name} : {expression} = true := by decide +kernel")
        lines.append(f"#print axioms {name}")
    lines.append("end W406Inventory")
    return ("\n".join(lines) + "\n").encode()

def checked_names(rows, log):
    wanted = [f"'W406Inventory.row_{n:05d}' does not depend on any axioms" for n, _ in rows]
    return log.splitlines() == wanted

def prove_group(modules, out, rows, memory, single_memory, failed, minimal):
    name = f"rows_{rows[0][0]:05d}_{rows[-1][0]:05d}"
    source, log, receipt = (out / (name + suffix) for suffix in (".lean", ".log", ".json"))
    data = source_for(rows, minimal)
    sha = digest(data)
    if receipt.is_file() and log.is_file():
        old = json.loads(receipt.read_text())
        if old["exit_status"] == 0 and old["source_sha256"] == sha and checked_names(rows, log.read_text()):
            return len(rows)
    source.write_bytes(data)
    cap = single_memory if len(rows) == 1 else memory
    command = ["lean", "-j1", "-M", str(cap), "-DwarningAsError=true", str(source)]
    start = time.monotonic()
    with log.open("w") as target:
        rc = subprocess.run(command, cwd=modules, env={**os.environ, "LEAN_PATH": str(modules)},
                            stdout=target, stderr=subprocess.STDOUT, check=False).returncode
    elapsed = round(time.monotonic() - start, 3)
    transcript = log.read_text()
    write_json(receipt, {"command": command, "exit_status": rc, "source_sha256": sha,
                         "stdout_sha256": digest(log.read_bytes()), "elapsed_seconds": elapsed,
                         "first_row": rows[0][0], "last_row": rows[-1][0], "rows": len(rows)})
    if rc == 0:
        if not checked_names(rows, transcript):
            raise RuntimeError(f"invalid axiom inventory in {log}")
        return len(rows)
    if len(rows) == 1:
        failed.append(rows[0][0])
        print(f"row {rows[0][0]} failed with exit {rc}; kept {log.name}", flush=True)
        return 0
    mid = len(rows) // 2
    return (prove_group(modules, out, rows[:mid], memory, single_memory, failed, minimal)
            + prove_group(modules, out, rows[mid:], memory, single_memory, failed, minimal))

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("evidence", type=Path)
    parser.add_argument("modules", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--group", type=int, default=12)
    parser.add_argument("--memory", type=int, default=900)
    parser.add_argument("--single-memory", type=int, default=1200)
    parser.add_argument("--first", type=int, default=0)
    parser.add_argument("--last", type=int, default=3972)
    profiles = parser.add_mutually_exclusive_group()
    profiles.add_argument("--minimal-imports", action="store_true", help="Load only the exact imported Init modules")
    profiles.add_argument("--compact-sort", action="store_true", help="Use the exact ProofSort with import Init")
    args = parser.parse_args()
    if not 0 <= args.first <= args.last < 3973:
        parser.error("invalid inclusive row range")
    if min(args.group, args.memory, args.single_memory) < 1:
        parser.error("group and memory limits must be positive")
    modules, out = args.modules.resolve(), args.output.resolve()
    compiler = subprocess.check_output(["lean", "--version"], text=True).strip()
    if "version 4.33.1," not in compiler or COMPILER not in compiler:
        raise ValueError("unexpected Lean compiler")
    hashes = dict(MODULES)
    if args.compact_sort:
        hashes["ProofSort"] = COMPACT_PROOF_SORT
    if args.minimal_imports:
        hashes = MINIMAL_MODULES
    for name, sha in hashes.items():
        prefix = modules / "MathFleet" / "W406" / name
        if digest(prefix.with_suffix(".lean").read_bytes()) != sha or not prefix.with_suffix(".olean").is_file():
            raise ValueError(f"missing or unrecognized {name} module")
    packed = checked_bytes(args.evidence / CATALOGUE, GZIP_BLOB)
    records = [json.loads(checked_bytes(args.evidence / ROOT, ROOT_BLOB))["root"],
               *(json.loads(line) for line in gzip.decompress(packed).splitlines())]
    if len(records) != 3973:
        raise ValueError("unexpected row inventory")
    rows = [(i, proposition(r)) for i, r in enumerate(records)]
    out.mkdir(parents=True, exist_ok=True)
    identity = {"compiler": compiler, "w114_commit": W114, "root_blob": ROOT_BLOB,
                "catalogue_blob": GZIP_BLOB, "module_sha256": hashes,
                "generator_sha256": digest(Path(__file__).read_bytes()),
                "row_parser_sha256": digest(Path(__file__).with_name("catalogue.py").read_bytes())}
    marker = out / "inputs.json"
    if marker.exists() and json.loads(marker.read_text()) != identity:
        raise ValueError("incompatible existing proof inventory")
    write_json(marker, identity)
    total, failed = 0, []
    selected = args.last - args.first + 1
    progress = out / f"progress-{args.first:05d}-{args.last:05d}.json"
    for i in range(args.first, args.last+1, args.group):
        while (out / "PAUSE").exists():
            time.sleep(1)
        group = rows[i:min(i + args.group, args.last+1)]
        total += prove_group(modules, out, group, args.memory, args.single_memory, failed, args.minimal_imports)
        write_json(progress, {"accepted": total, "selected": selected, "first": args.first,
                              "last": args.last, "checked_through": group[-1][0], "failed_rows": failed})
        if total % 120 == 0 or group[-1][0] == args.last:
            print(f"kernel verified {total}/{selected} rows with empty axiom lists", flush=True)
    if failed:
        raise SystemExit(1)

if __name__ == "__main__":
    main()
