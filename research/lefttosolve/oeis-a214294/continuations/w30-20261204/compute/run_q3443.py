"""Reproduce the 33-square formulas and seek a checked result for quadrant branch q3443."""
import gzip
import hashlib
import json
import lzma
import os
from pathlib import Path
import resource
import shutil
import subprocess
import sys
import tarfile
import time

BASE = Path.cwd()
RUNS = BASE / "archive/research/math-fleet/workers/w10/runs"
FROZEN = RUNS / "20261203T2340Z-completion"
CHECKPOINT = FROZEN / "checkpoint-20261204T0026Z"
CHECKER = RUNS / "20261203T1455Z-new-math/packing35/source-audit/release-0937"
WORK = BASE / "work"
PACKING = WORK / "packing33"
OUT = BASE / "results"
CADICAL = BASE / "solver/build/cadical"
BASELINE = "88c79e38979c0256411f6e17bfad124efde9ba8d86b77f4315285e0965f93b69"
CONTROL = "f10d200dd6c20e797120c207c41191eac8d5f42795520cace4d7845825a68367"
Q3443 = "ce4cffc3a2d77e46002d0417c7e07f8d5877513202560a7bcb32ce7405187288"


def digest(path):
    with path.open("rb") as src:
        return hashlib.file_digest(src, "sha256").hexdigest()


def save(path, data):
    path.write_text(json.dumps(data, indent=2, sort_keys=True) + "\n")


def copy_xz(source, destination):
    with source.open("rb") as src, lzma.open(destination, "wb", preset=1) as dst:
        shutil.copyfileobj(src, dst)


def prepare():
    shutil.copytree(FROZEN / "packing33", PACKING)
    shutil.copytree(CHECKPOINT / "packing33", PACKING, dirs_exist_ok=True)
    manifest = json.loads((CHECKPOINT / "packets.json").read_text())
    packet, = [p for p in manifest if p["filename"] == "verified-full-board-consequences.tar.xz"]
    archive = WORK / packet["filename"]
    with archive.open("wb") as dst:
        for part in packet["parts"]:
            src = CHECKPOINT / part["path"]
            assert src.stat().st_size == part["bytes"] and digest(src) == part["sha256"]
            with src.open("rb") as f:
                shutil.copyfileobj(f, dst)
    assert archive.stat().st_size == packet["bytes"]
    assert digest(archive) == packet["sha256"] == "0fd822ed9765fe18e7ae6bc18c1857c5cf85f9d05bbe764ec7375d2d08dc4193"
    masks = WORK / "packing-computation/lift17/nw-masks.json"
    masks.parent.mkdir(parents=True)
    with tarfile.open(archive, "r:xz") as t:
        member, = [m for m in t.getmembers() if m.name.removeprefix("./") == "lift17/nw-masks.json"]
        assert member.isfile() and member.size == 11208
        masks.write_bytes(t.extractfile(member).read())
    assert digest(masks) == "af1226c72798a25c1c290dc8e3d5280815309bfe9bedc0604721e649225d0754"
    baseline = PACKING / "independent-baseline.json"
    expected = baseline.read_bytes()
    subprocess.run([sys.executable, "-I", str(PACKING / "independent_baseline.py")], check=True)
    assert baseline.read_bytes() == expected
    assert json.loads(expected)["cnf_sha256"] == BASELINE
    shutil.copy2(baseline, OUT / baseline.name)
    sys.path[:0] = [str(PACKING), str(CHECKER)]
    import mincap7
    import split_mincap7
    q2552 = mincap7.build(2)[0]
    assert digest(q2552) == "c5eb9827c5e8cc6407c4f2f26252f7ce23df188a3d9b7b5ec79b75d5241f33c4"
    control, _ = split_mincap7.build(0, 0)
    branch, tiles, holes, quadrants, cross = mincap7.build(3)
    assert digest(control) == CONTROL and digest(branch) == Q3443
    shutil.copy2(branch.with_suffix(".model.json"), OUT / "q3443.model.json")
    save(OUT / "input-receipt.json", {
        "source_commit": "baff14066af3401d231f9ac785a589d1e6b4abf1",
        "runner_commit": os.environ["GITHUB_SHA"],
        "solver_commit": "f13d74439a5b5c963ac5b02d05ce93a8098018b8",
        "solver_binary_sha256": digest(CADICAL), "baseline_sha256": BASELINE,
        "q2552_p00_sha256": CONTROL, "q3443_sha256": Q3443, "masks_sha256": digest(masks),
        "checker_sha256": digest(CHECKER / "check_lrat.mjs"), "trimmer_sha256": digest(CHECKER / "trim.py"),
    })
    return control, branch, (tiles, holes, quadrants, cross)


def check_witness(cnf, log, geometry, destination):
    tiles, hole_vars, quadrants, cross = geometry
    assignment = {int(s) for line in log.read_text().splitlines() if line.startswith("v ")
                  for s in line[2:].split() if int(s) != 0}
    assert not assignment.intersection(-lit for lit in assignment)
    with cnf.open() as f:
        _, _, variables, clauses = f.readline().split()
        assert len(assignment) == int(variables)
        count = 0
        for line in f:
            literals = list(map(int, line.split()))
            assert literals[-1] == 0 and any(lit in assignment for lit in literals[:-1])
            count += 1
        assert count == int(clauses)
    selected = [tile for k, tile in enumerate(tiles, 1) if k in assignment]
    board = {(r, c) for r in range(33) for c in range(33)}
    used = set()
    for r, c, horizontal_row, vertical_col in selected:
        assert horizontal_row in (0, 2) and vertical_col in (0, 2)
        footprint = {(r + horizontal_row, c + k) for k in range(3)} | {(r + k, c + vertical_col) for k in range(3)}
        assert len(footprint) == 5 and footprint <= board and footprint.isdisjoint(used)
        used.update(footprint)
    holes = board - used
    assert holes == {pt for pt, var in hole_vars.items() if var in assignment}
    assert len(holes) <= 14 and holes.isdisjoint(cross)
    assert all(len(holes & region) <= cap for region, cap in zip(quadrants, [3, 4, 4, 3]))
    save(destination, {"placements": selected, "uncovered": sorted(holes), "cnf_sha256": digest(cnf)})
    return {"tiles": len(selected), "holes": len(holes), "witness_sha256": digest(destination)}


def proof_limit():
    resource.setrlimit(resource.RLIMIT_FSIZE, (2 * 1024**3, 2 * 1024**3))


def solve(cnf, seed, seconds, geometry=None):
    from trim import trim
    stem = cnf.stem
    recorded = OUT / f"{stem}.raw.lrat.gz"
    log = OUT / f"{stem}.solver.log"
    receipt = OUT / f"{stem}.result.json"
    copy_xz(cnf, OUT / f"{stem}.cnf.xz")
    cmd = [str(CADICAL), "--no-elim", "--no-chrono", f"--seed={seed}",
           "--lrat", "--no-binary", "-t", str(seconds), str(cnf), str(recorded)]
    info = {"scope": "one finite branch", "whole_root_solved": False, "official_checked": False,
            "cnf_sha256": digest(cnf), "command": cmd, "status": "STARTED"}
    save(receipt, info)
    start = time.monotonic()
    with log.open("wb") as dst:
        try:
            code = subprocess.run(cmd, stdout=dst, stderr=subprocess.STDOUT, timeout=seconds + 45,
                                  preexec_fn=proof_limit).returncode
        except subprocess.TimeoutExpired:
            code = 124
    info.update(solver_exit=code, elapsed_seconds=time.monotonic() - start, log_sha256=digest(log))
    if recorded.exists():
        info.update(recorded_sha256=digest(recorded), recorded_bytes=recorded.stat().st_size)
    info["status"] = {0: "UNKNOWN", 10: "SAT_UNCHECKED", 20: "UNSAT_UNCHECKED",
                      124: "WALL_TIMEOUT", -25: "PROOF_FILE_LIMIT"}.get(code, "SOLVER_ERROR")
    save(receipt, info)
    try:
        if code == 20:
            raw = WORK / f"{stem}.raw.lrat"
            allowance = min(6 * 1024**3, shutil.disk_usage(WORK).free - 2 * 1024**3)
            with gzip.open(recorded, "rb") as src, raw.open("wb") as dst:
                while chunk := src.read(1024**2):
                    if dst.tell() + len(chunk) > allowance:
                        raise RuntimeError("uncompressed terminal proof exceeds replay budget")
                    dst.write(chunk)
            info.update(raw_sha256=digest(raw), raw_bytes=raw.stat().st_size)
            trimmed = OUT / f"{stem}.trim.lrat.xz"
            info["trim"] = trim(raw, cnf, trimmed)
            plain = WORK / f"{stem}.trim.lrat"
            with lzma.open(trimmed, "rb") as src, plain.open("wb") as dst:
                shutil.copyfileobj(src, dst)
            replay = subprocess.run(["node", "--max-old-space-size=4096", str(CHECKER / "check_lrat.mjs"),
                                     str(cnf), str(plain)], capture_output=True, text=True, timeout=360)
            (OUT / f"{stem}.replay.log").write_text(replay.stdout + replay.stderr)
            replay.check_returncode()
            checked = json.loads(replay.stdout)
            assert checked["empty"] is True and checked["derived"] > 0
            info.update(status="CHECKED_BRANCH_UNSAT", checker=checked, proof_sha256=digest(plain),
                        compressed_proof_sha256=digest(trimmed))
            plain.unlink()
            raw.unlink()
            recorded.unlink()
        elif code == 10:
            if geometry is None:
                raise ValueError("positive control unexpectedly returned SAT")
            witness = check_witness(cnf, log, geometry, OUT / f"{stem}.witness.json")
            info.update(status="CHECKED_PHYSICAL_WITNESS", **witness)
            if recorded.exists():
                recorded.unlink()
        elif code in (0, 124, -25):
            info["incomplete_trace"] = True
            info["retained_trace"] = recorded.name if recorded.exists() else None
        else:
            raise RuntimeError(f"CaDiCaL exit {code}")
    except Exception as error:
        info["verification_error"] = repr(error)
        raise
    finally:
        save(receipt, info)
    print(stem, info["status"], flush=True)
    return info["status"]


def main():
    OUT.mkdir(exist_ok=True)
    control, branch, geometry = prepare()
    assert solve(control, 330700, 90) == "CHECKED_BRANCH_UNSAT"
    solve(branch, 330703, 600, geometry)


if __name__ == "__main__":
    main()
