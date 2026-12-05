"""Obtain and independently verify a positive-hint LRAT proof of the width-45 catalogue."""
import argparse
import gzip
from hashlib import sha256
import io
import json
import os
from pathlib import Path
import subprocess


def digest(stream):
    h = sha256()
    for s in iter(lambda: stream.read(1 << 20), b""):
        h.update(s)
    return h.hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cnf", type=Path)
    parser.add_argument("cadical", type=Path)
    parser.add_argument("lrat_check", type=Path)
    parser.add_argument("--archive", type=Path)
    args = parser.parse_args()
    fd = os.memfd_create("catalogue-proof", flags=0)
    proof = f"/proc/self/fd/{fd}"
    opts = ["--plain", "--lrat", "--no-binary", "-q"]
    cmd = [str(args.cadical.resolve()), *opts, str(args.cnf), proof]
    sat = subprocess.run(cmd, pass_fds=(fd,), capture_output=True, timeout=600)
    assert sat.returncode == 20 and b"s UNSATISFIABLE" in sat.stdout, (sat.returncode, sat.stdout[-300:])
    os.lseek(fd, 0, 0)
    chk = subprocess.run([str(args.lrat_check.resolve()), str(args.cnf), proof], pass_fds=(fd,),
                         capture_output=True, timeout=600)
    assert chk.returncode == 0 and b"VERIFIED" in chk.stdout, (chk.returncode, chk.stdout[-400:])
    os.lseek(fd, 0, 0)
    with os.fdopen(fd, "rb") as raw:
        output = io.BytesIO()
        h = sha256()
        size = additions = hints = 0
        last_empty = False
        with gzip.GzipFile(fileobj=output, mode="wb", mtime=0, compresslevel=4) as compressed:
            for line in raw:
                h.update(line)
                size += len(line)
                compressed.write(line)
                tokens = line.split()
                if not tokens or tokens[1] == b"d":
                    continue
                j = tokens.index(b"0", 1)
                assert tokens[-1] == b"0" and all(int(t)>0 for t in tokens[j+1:-1])
                additions += 1
                hints += len(tokens)-j-2
                last_empty = last_empty or j==1
        assert last_empty
        data = output.getvalue()
        if args.archive:
            args.archive.write_bytes(data)
    result = {"scope": "Completeness of the 2,892 size-23 masks in 45 positions",
              "solver_version": subprocess.check_output([str(args.cadical.resolve()), "--version"], text=True).strip(),
              "solver_options": opts, "solver_exit": sat.returncode, "solver_stdout": sat.stdout.decode(),
              "checker_exit": chk.returncode, "checker_stdout": chk.stdout.decode(),
              "cnf_sha256": sha256(args.cnf.read_bytes()).hexdigest(), "raw_bytes": size,
              "raw_sha256": h.hexdigest(), "gzip_bytes": len(data), "gzip_sha256": sha256(data).hexdigest(),
              "learned_additions": additions, "positive_hints": hints}
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
