#!/usr/bin/env python3
"""Compare closed W84 cut proofs in fresh, sequential native Lean processes."""
import argparse
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

GOALS = [2, 6, 14, 18, 22, 26, 34, 38, 42, 46, 54, 58, 62]
SCOPED = "set_option maxRecDepth 65536 in\nset_option maxHeartbeats 40000000 in\n"

def initial_row(table, index):
    match = re.search(r"def count : ℕ := (\d+)", table)
    if not match or not (0 <= index < int(match.group(1))):
        raise ValueError(f"stage index outside table: {index}")
    word = re.search(r"def row \(j : ℕ\) : Job :=\s*let z := (0x[0-9a-fA-F]+) >>> \(140\s*\*\s*j\)", table)
    if not word:
        raise ValueError("unsupported packed job representation")
    row = int(word.group(1), 16) >> (140 * index)
    return (row >> 72) % 16, row % 2**32, (row >> 32) % 2**32, (row >> 64) % 256, [
        d for d in GOALS if (row >> (76+d)) & 1
    ]

GENERIC = """private theorem fromJob (j : ℕ) (r : Job) (matches : row j = r)
    (checked : sharded marked r.remaining r.a r.s r.i r.ds = true) : stage j = true := by
  unfold stage
  rw [matches]
  exact checked

"""

def probe(method, index, table):
    start = "import W9061584.ShardData\n\nnamespace W9061584.Search.Cuts\nopen W9061584.Search\n\n"
    if method == "baseline":
        return start + "private theorem importOnly : true = true := rfl\nend W9061584.Search.Cuts\n"
    if method == "literal":
        m, a, s, i, ds = initial_row(table, index)
        job = f"⟨{m}, {a}, {s}, {i}, {ds}⟩"
        body = (GENERIC + SCOPED + f"private theorem computed : sharded marked {m} {a} {s} {i} {ds} = true := by decide +kernel\n\n" +
                SCOPED + f"private theorem checked : stage {index} = true :=\n  fromJob {index} {job} (by decide +kernel) computed\n")
    else:
        term = {"kernel": "by decide +kernel", "rfl": "Eq.refl true"}[method]
        body = SCOPED + f"private theorem checked : stage {index} = true := {term}\n"
    return start + body + "\nend W9061584.Search.Cuts\n"

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("module_dir", type=Path, help="directory containing the matching W9061584/ShardData.olean")
    p.add_argument("--table", type=Path, required=True, help="matching ShardData.lean or flattened solution")
    p.add_argument("--methods", nargs="+", default=["baseline", "kernel", "literal", "rfl"],
                   choices=["baseline", "kernel", "literal", "rfl"])
    p.add_argument("--stages", nargs="+", type=int, default=[121, 161])
    p.add_argument("--cap-mb", type=int, default=13000, help="Lean allocator guard, independent of reported process RSS")
    p.add_argument("--lean", default="lean", help="Lean executable in preconfigured pinned project environment")
    p.add_argument("--timeout", type=int, default=180)
    args = p.parse_args()
    directory = args.module_dir.resolve()
    table = args.table.read_text()
    if not (directory / "W9061584/ShardData.olean").is_file():
        p.error("matching ShardData.olean is required")
    with TemporaryDirectory(dir=directory, prefix="w84-probe-") as tmp:
        for method in args.methods:
            for idx in (args.stages[:1] if method=="baseline" else args.stages):
                source = Path(tmp) / "CutProbe.lean"
                timings = Path(tmp) / "time.txt"
                source.write_text(probe(method, idx, table))
                command = ["/usr/bin/time", "-o", str(timings), "-f", "%e %U %S %M", args.lean,
                           "-j1", "-M", str(args.cap_mb), str(source)]
                try:
                    run = subprocess.run(command, cwd=directory, text=True, capture_output=True, timeout=args.timeout)
                except subprocess.TimeoutExpired:
                    print(json.dumps({"method": method, "stage": idx, "timeout_seconds": args.timeout}), flush=True)
                    continue
                timing = timings.read_text().splitlines()[-1].split()
                elapsed, user, system = map(float, timing[:3])
                print(json.dumps({"method": method, "stage": idx, "exit": run.returncode,
                      "elapsed_s": elapsed, "user_s": user, "sys_s": system, "max_rss_kib": int(timing[3]),
                      "diagnostics": (run.stdout + run.stderr).strip()}), flush=True)

if __name__ == "__main__":
    main()
