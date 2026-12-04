"""One bounded search for the combined minimum-five lower extension."""
import argparse
from pathlib import Path
import gzip
import json
import lzma
import os
import resource
import shutil
import signal
import subprocess
import sys
import tempfile
import time

sys.path.insert(0, str(Path(__file__).resolve().parent))
from build_lower import COLS, ROWS, build, digest, save

EXPECTED_CNF = "0939cf47cb329f8be4e8b7bcb727538097c1a54433d9c2ad701b813af374c4b5"
CHECKER_SHA = "85148216448a5364afb1f22bdd297cf3298874fe4aa8476568bd3012bd586071"
TRIM_SHA = "60f8cec8d5918a2fac6527ed1df71d7c224eaa8796006e909840ef9af33d330d"


def check_positive(cnf, log, geometry, output):
    tiles, masks, tile_vars, hole_vars, selectors = geometry
    assignment = {int(word) for line in log.read_text().splitlines() if line.startswith("v ")
                  for word in line[2:].split() if int(word)}
    assert not any(-lit in assignment for lit in assignment)
    with cnf.open() as f:
        _, _, nv, nc = f.readline().split()
        assert {abs(lit) for lit in assignment} == set(range(1, int(nv)+1))
        checked = 0
        for line in f:
            clause = list(map(int, line.split()))
            assert clause[-1] == 0 and any(lit in assignment for lit in clause[:-1])
            checked += 1
        assert checked == int(nc)
    mask, = [mask for mask, var in selectors.items() if var in assignment]
    occupied = {cell for cell in range(2 * COLS) if mask >> cell & 1}
    selected = []
    for tile, var in tile_vars.items():
        if var not in assignment:
            continue
        r, c, a, b = tile
        assert 0 <= r < ROWS-2 and 0 <= c < COLS-2 and a in (0,2) and b in (0,2)
        # Verify the five actual cells, independent of the incidence table.
        cells = {COLS*(r+i) + c+j for i in range(3) for j in range(3)
                 if i == a or j == b}
        assert len(cells) == 5 and occupied.isdisjoint(cells)
        occupied.update(cells)
        selected.append([r+16, c, a//2, b//2])
    holes = set(range(ROWS*COLS)) - occupied
    assert len(holes) <= 9
    assert holes == {cell for cell, var in enumerate(hole_vars) if var in assignment}
    save(output / "m5-lower-witness.json", {
        "cnf_sha256":digest(cnf), "mask_hex":f"{mask:017x}",
        "upper_profile_candidates":masks[mask],
        "lower_tiles_global_anchor_and_0_1_flags":selected,
        "lower_uncovered_global_cells":[[16+i//COLS,i%COLS] for i in sorted(holes)],
        "upper_tile_witness_verified":False, "whole_board_witness":False,
    })


def limit_trace_size():
    resource.setrlimit(resource.RLIMIT_FSIZE, (2*1024**3, 2*1024**3))


def run_solver(command, log, seconds):
    with log.open("wb") as f:
        child = subprocess.Popen(command, stdout=f, stderr=subprocess.STDOUT,
                                 start_new_session=True, preexec_fn=limit_trace_size)
        try:
            return child.wait(timeout=seconds+30)
        except subprocess.TimeoutExpired:
            os.killpg(child.pid, signal.SIGTERM)
            try:
                child.wait(timeout=5)
            except subprocess.TimeoutExpired:
                os.killpg(child.pid, signal.SIGKILL)
                child.wait()
            return 124


def decompress(source, target, opener):
    allowance = min(6*1024**3, shutil.disk_usage(target.parent).free - 2*1024**3)
    with opener(source, "rb") as src, target.open("wb") as dst:
        while chunk := src.read(1024**2):
            if dst.tell() + len(chunk) > allowance:
                raise RuntimeError("insufficient replay storage budget; native trace retained")
            dst.write(chunk)


def check_negative(cnf, native, checker_dir, output, result):
    assert digest(checker_dir / "trim.py") == TRIM_SHA
    assert digest(checker_dir / "check_lrat.mjs") == CHECKER_SHA
    trimmed = output / "m5-lower.trim.lrat.xz"
    # Keep the native gzip proof on disk for every status, including replay failure.
    with tempfile.TemporaryDirectory(prefix="m5-replay-") as scratch:
        plain = Path(scratch) / "raw.lrat"
        decompress(native, plain, gzip.open)
        hook = ("from pathlib import Path; import sys; "
                "sys.path.insert(0,sys.argv[1]); from trim import trim; "
                "trim(*(Path(s) for s in sys.argv[2:]))")
        with (output / "trim.log").open("wb") as log:
            subprocess.run([sys.executable, "-I", "-c", hook, str(checker_dir),
                            str(plain), str(cnf), str(trimmed)],
                           check=True, timeout=360, stdout=log, stderr=subprocess.STDOUT)
        plain.unlink()
        result["trimmed_xz_sha256"] = digest(trimmed)
        decompress(trimmed, plain, lzma.open)
        result["trimmed_lrat_sha256"] = digest(plain)
        replay = subprocess.run(["node", "--max-old-space-size=4096", str(checker_dir/"check_lrat.mjs"),
                                 str(cnf), str(plain)], capture_output=True, timeout=360)
        (output / "replay.log").write_bytes(replay.stdout + replay.stderr)
        replay.check_returncode()
        meta = json.loads(replay.stdout)
        assert meta["empty"] is True and meta["derived"] > 0
        result["checker"] = meta


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--checkpoint", type=Path, required=True)
    parser.add_argument("--checker-dir", type=Path, required=True)
    parser.add_argument("--cadical", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--seconds", type=int, default=600, choices=range(1,601), metavar="1..600")
    args = parser.parse_args()
    output = args.output.resolve()
    output.mkdir(parents=True, exist_ok=False)
    cnf, *geo = build(args.checkpoint, output)
    assert digest(cnf) == EXPECTED_CNF
    solver = args.cadical.resolve()
    native = output / "m5-lower.raw.lrat.gz"
    log = output / "solver.log"
    command = [str(solver), "--no-elim", "--no-chrono", "--seed=330505",
               "--lrat", "--no-binary", "-t", str(args.seconds), str(cnf), str(native)]
    receipt = output / "result.json"
    result = {"scope":"minimum-five lower extension across 299 interfaces",
              "root_solved":False, "official_checked":False, "status":"STARTED",
              "solver_command":command, "seconds":args.seconds,
              "runner_commit":os.environ.get("GITHUB_SHA"), "solver_sha256":digest(solver),
              "solver_version":subprocess.check_output([str(solver),"--version"],text=True).strip(),
              "cnf_sha256":EXPECTED_CNF, "physical_witness_requires_upper_reconstruction":True}
    save(receipt,result)
    start = time.monotonic()
    rc = run_solver(command,log,args.seconds)
    result.update(solver_exit=rc, elapsed_seconds=round(time.monotonic()-start,3),
                  solver_log_sha256=digest(log))
    result["status"] = {0:"UNKNOWN", 10:"SAT_UNCHECKED", 20:"UNSAT_UNCHECKED",
                        124:"WALL_TIMEOUT", -25:"PROOF_FILE_LIMIT"}.get(rc,"SOLVER_ERROR")
    if native.exists():
        result.update(native_trace_name=native.name, native_trace_bytes=native.stat().st_size,
                      native_trace_sha256=digest(native))
    save(receipt,result)
    try:
        if rc == 10:
            check_positive(cnf,log,geo,output)
            result["status"] = "CHECKED_LOWER_WITNESS_UPPER_RECONSTRUCTION_PENDING"
        elif rc == 20:
            check_negative(cnf,native,args.checker_dir.resolve(),output,result)
            result["status"] = "CHECKED_LOWER_TABLE_UNSAT"
        elif rc not in (0,124,-25):
            raise RuntimeError(f"unexpected solver exit {rc}")
    except Exception as error:
        result["verification_error"] = repr(error)
        raise
    finally:
        save(receipt,result)
    print(result["status"],flush=True)


if __name__ == "__main__":
    main()
