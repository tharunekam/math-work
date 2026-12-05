"""Produce a canonical W140 proof from a phase-selected augmented core, using memory for intermediates."""
import argparse
from contextlib import ExitStack
import gzip
from hashlib import sha256
import json
import os
from pathlib import Path
import random
import runpy
import subprocess


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("cnf", "augmented", "implications", "core", "models", "solver", "w93_replay", "checker", "output"):
        parser.add_argument(key, type=Path)
    parser.add_argument("--seed", required=True, type=int)
    parser.add_argument("--model", required=True, type=int)
    parser.add_argument("--internal-probe", action="store_true")
    args = parser.parse_args()
    rows = [list(map(int, l.split()[:-1])) for l in args.augmented.read_text().splitlines()[1:]]
    active = json.loads(args.core.read_text())["next_active"]
    n = max(abs(v) for row in rows for v in row)
    model = 0 if args.model < 0 else int(json.loads(args.models.read_text())[args.model]["true_variables"],16)
    perm = list(range(1, n+1))
    random.Random(args.seed).shuffle(perm)
    perm = [-v if model >> k & 1 else v for k,v in enumerate(perm)]
    inv = [0]*n
    for old,new in enumerate(perm,1):
        inv[abs(new)-1] = old if new > 0 else -old
    def convert(x, table):
        return table[abs(x)-1] if x > 0 else -table[abs(x)-1]
    def identify(j):
        return active[j-1] if j <= len(active) else len(rows)+j-len(active)
    with ExitStack() as files:
        def memory(name):
            fd = os.memfd_create(name)
            files.callback(os.close,fd)
            return fd, Path("/proc/self/fd") / str(fd)
        cnf_fd, cnf = memory("w140-permuted")
        raw_fd, raw = memory("w140-lrat")
        _, canonical = memory("w140-canonical")
        trimmed_fd, trimmed = memory("w140-trimmed")
        with cnf.open("w") as dst:
            print("p cnf", n, len(active), file=dst)
            for j in active:
                print(*(convert(x, perm) for x in rows[j-1]), 0, file=dst)
        command = [str(args.solver), "--plain","--stabilizeonly","--no-chrono",
                   *(["--probe"] if args.internal_probe else []), "--lrat","--no-binary",str(cnf),str(raw)]
        result = subprocess.run(command,pass_fds=(cnf_fd,raw_fd),capture_output=True,timeout=180)
        if result.returncode != 20:
            raise ValueError(f"Solver did not report UNSAT (exit {result.returncode})")
        with canonical.open("w") as out, raw.open() as stream:
            out.write(args.implications.read_text())
            for line in stream:
                t = line.split()
                if t[1] == "d":
                    continue
                values = list(map(int,t))
                cut = values.index(0,1)
                if any(x<=0 for x in values[cut+1:-1]):
                    raise ValueError("The selected trace is not positive RUP")
                print(identify(values[0]), *(convert(x,inv) for x in values[1:cut]),
                      0, *(identify(j) for j in values[cut+1:-1]), 0, file=out)
        runpy.run_path(str(args.w93_replay))["replay"](args.cnf,canonical,trimmed)
        verdict = subprocess.run([str(args.checker),str(args.cnf),str(trimmed)],
                                 pass_fds=(trimmed_fd,),capture_output=True,text=True,timeout=180)
        if verdict.returncode!=0 or "VERIFIED" not in verdict.stdout:
            raise ValueError(verdict.stdout+verdict.stderr)
        data=trimmed.read_bytes()
        tmp=args.output.with_suffix(".tmp")
        tmp.write_bytes(gzip.compress(data,mtime=0))
        tmp.replace(args.output)
        info=dict(seed=args.seed,model=args.model,internal_probe=args.internal_probe,core_sha256=sha256(args.core.read_bytes()).hexdigest(),
                  trace_sha256=sha256(data).hexdigest(),compressed_bytes=args.output.stat().st_size,
                  checker_exit=verdict.returncode,checker_stdout=verdict.stdout)
        print(json.dumps(info,indent=2))
if __name__=="__main__":
    main()
