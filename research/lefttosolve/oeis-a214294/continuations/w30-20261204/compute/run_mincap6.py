"""Generate and certify one of the 43 physical minimum-cap-six packing cases."""
import argparse
import gzip
import hashlib
import itertools
import json
import lzma
import os
from pathlib import Path
import resource
import shutil
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from run_q3443 import copy_xz, digest, save

FROZEN = "baff14066af3401d231f9ac785a589d1e6b4abf1"
SOLVER = "f13d74439a5b5c963ac5b02d05ce93a8098018b8"
RUNS = Path("archive/research/math-fleet/workers/w10/runs")
SOURCE = RUNS / "20261203T2340Z-completion"
AUDIT = SOURCE / "checkpoint-20261204T0026Z/checkpoint-audit"
MODEL = SOURCE / "packing33"
CHECKER = RUNS / "20261203T1455Z-new-math/packing35/source-audit/release-0937"
BUNDLE = Path("bundle")
OUT = Path("results")
N = 33
SECONDS = 180
REGIONS = [[(r, c) for r in rows for c in cols]
           for rows in (range(16), range(16, 17), range(17, 33))
           for cols in (range(16), range(16, 17), range(17, 33))]


def compositions(total, count):
    if count == 1:
        yield (total,)
        return
    for first in range(total + 1):
        for tail in compositions(total - first, count - 1):
            yield (first,) + tail


def orientations(v):
    square = tuple(tuple(v[3*r:3*r+3]) for r in range(3))
    for _ in range(4):
        yield tuple(x for row in square for x in row)
        yield tuple(x for row in square for x in reversed(row))
        square = tuple(zip(*square[::-1]))


def six_orbits():
    # Four corners have at least two holes, leaving six to distribute.
    corners = {0, 2, 6, 8}
    found = set()
    for extra in compositions(6, 9):
        v = tuple(k + (2 if i in corners else 0) for i, k in enumerate(extra))
        if v[4] > 1:
            continue
        images = list(orientations(v))
        if min(sum(x[:3]) for x in images) == 6:
            found.add(min(x for x in images if sum(x[:3]) == 6))
    cases = sorted(found)
    assert len(cases) == 43
    assert sum(any(v[i] == 2 for i in corners) for v in cases) == 34
    return cases


def footprint(tile):
    r, c, dr, dc = tile
    assert 0 <= r < 31 and 0 <= c < 31 and dr in (0, 2) and dc in (0, 2)
    return {(r+dr, c+i) for i in range(3)} | {(r+i, c+dc) for i in range(3)}


def verify_cuts(masks):
    """A cut is valid if no disjoint physical tiles can cover every cell in it."""
    incident = [[] for _ in range(N*N)]
    shapes = set()
    for t in itertools.product(range(31), range(31), (0, 2), (0, 2)):
        points = footprint(t)
        assert len(points) == 5
        indices = [N*r+c for r, c in points]
        shape = sum(1 << i for i in indices)
        shapes.add(shape)
        for i in indices:
            incident[i].append(shape)
    assert len(shapes) == 3844
    cuts = []
    for original in masks:
        assert original and all(len(p) == 2 and all(type(i) is int and 0 <= i < N for i in p) for p in original)
        assert len(set(map(tuple, original))) == len(original)
        for flip_r, flip_c in itertools.product((False, True), repeat=2):
            pts = sorted((32-r if flip_r else r, 32-c if flip_c else c) for r,c in original)
            visits = 0

            def cover(remaining, occupied):
                nonlocal visits
                visits += 1
                if visits > 200000:
                    raise RuntimeError("cut verification exhausted its search budget")
                if not remaining:
                    return True
                todo = remaining
                candidates = None
                while todo:
                    bit = todo & -todo
                    todo ^= bit
                    valid = [s for s in incident[bit.bit_length()-1] if not s & occupied]
                    if not valid:
                        return False
                    if candidates is None or len(valid) < len(candidates):
                        candidates = valid
                return any(cover(remaining & ~s, occupied | s) for s in candidates)

            assert not cover(sum(1 << (N*r+c) for r,c in pts), 0)
            cuts.append({"cells": pts, "exhaustive_nodes": visits})
    assert len(cuts) == 132
    return cuts


def independent_hashes(cases, cuts):
    """Encode exact-one cells and prefix hole counters independently of prior_model."""
    incident = [[] for _ in range(N*N)]
    for i, t in enumerate(itertools.product(range(31), range(31), (0, 2), (0, 2)), 1):
        for r, c in footprint(t):
            incident[N*r+c].append(i)
    physical = []
    for i, ids in enumerate(incident):
        options = ids + [3845+i]
        physical.append(options)
        physical.extend([-a,-b] for a,b in itertools.combinations(options,2))

    def encode(rows):
        return "".join(" ".join(map(str, row))+" 0\n" for row in rows).encode("ascii")

    physical_bytes = encode(physical)
    geometry = [[3845+N*r+c for r,c in cut["cells"]] for cut in cuts]
    geometry_bytes = encode(geometry)

    def formula(regions, caps, use_cuts):
        high = 3844 + 1089
        extra = []
        for group, cap in zip(regions, caps):
            if cap >= len(group):
                continue
            for i,(r,c) in enumerate(group):
                v = 3845+N*r+c
                if cap == 0:
                    extra.append([-v])
                    continue
                row = high + i*cap + 1
                extra.append([-v,row])
                if i:
                    extra.extend([-j,j+cap] for j in range(row-cap,row))
                    extra.extend([-v,-j,j+cap+1] for j in range(row-cap,row-1))
                    extra.append([-v, -(row-1)])
            high += cap*len(group)
        count = len(physical)+len(extra)+(len(geometry) if use_cuts else 0)
        h = hashlib.sha256(f"p cnf {high} {count}\n".encode("ascii"))
        h.update(physical_bytes)
        h.update(encode(extra))
        if use_cuts:
            h.update(geometry_bytes)
        return h.hexdigest()

    base = formula([list(itertools.product(range(N),repeat=2))], [14], False)
    assert base == "88c79e38979c0256411f6e17bfad124efde9ba8d86b77f4315285e0965f93b69"
    return [formula(REGIONS, caps, True) for caps in cases]


def prepare():
    BUNDLE.mkdir()
    cases = six_orbits()
    frozen = json.loads((AUDIT/"physical-nine-region-budgets.json").read_text())
    assert [list(v) for v in cases] == frozen["6"]
    assert [len(g) for g in REGIONS] == [256,16,256,16,1,16,256,16,256]
    assert len(set().union(*map(set, REGIONS))) == 1089
    cuts = verify_cuts(json.loads((MODEL/"local-hole-cuts.json").read_text()))
    tools = {"prior_model.py": MODEL/"prior_model.py", "cadical": Path("solver/build/cadical"),
             "check_lrat.mjs": CHECKER/"check_lrat.mjs", "trim.py": CHECKER/"trim.py"}
    for name, source in tools.items():
        shutil.copyfile(source, BUNDLE/name)
    save(BUNDLE/"cuts.json", cuts)
    names = [*tools, "cuts.json"]
    save(BUNDLE/"manifest.json", {"source_commit": FROZEN, "solver_commit": SOLVER,
         "runner_commit": os.environ["GITHUB_SHA"], "cases": cases, "cuts": len(cuts),
         "frozen_budgets_sha256": digest(AUDIT/"physical-nine-region-budgets.json"),
         "local_masks_sha256": digest(MODEL/"local-hole-cuts.json"),
         "cnf_sha256": independent_hashes(cases, cuts),
         "files": {name: digest(BUNDLE/name) for name in names}})
    with open(os.environ["GITHUB_OUTPUT"], "a") as out:
        print("matrix=" + json.dumps(list(range(len(cases)))), file=out)
        print("manifest=" + digest(BUNDLE/"manifest.json"), file=out)


def build(index, caps):
    sys.path.insert(0, str(BUNDLE.resolve()))
    from prior_model import exact_cover
    groups = list(map(set, REGIONS))
    tiles, holes, variables, clauses = exact_cover(groups, caps)
    assert tiles == list(itertools.product(range(31), range(31), (0, 2), (0, 2)))
    assert len(holes) == 1089 and all(holes[r,c] == 3845 + N*r+c for r,c in holes)
    cuts = json.loads((BUNDLE/"cuts.json").read_text())
    for cut in cuts:
        clauses.append([holes[tuple(pt)] for pt in cut["cells"]])
    cnf = Path(f"m6-{index:02d}.cnf")
    with cnf.open("w", encoding="ascii", newline="\n") as out:
        out.write(f"p cnf {variables} {len(clauses)}\n")
        for row in clauses:
            out.write(" ".join(map(str, row)) + " 0\n")
    copy_xz(cnf, OUT/"case.cnf.xz")
    return cnf, tiles, holes


def witness(cnf, tiles, holes, caps):
    assignment = set()
    for line in (OUT/"solver.log").read_text().splitlines():
        if line.startswith("v "):
            assignment.update(int(k) for k in line.split()[1:] if int(k))
    with cnf.open() as src:
        _, _, n, count = src.readline().split()
        assert {abs(a) for a in assignment} == set(range(1, int(n)+1))
        assert len(assignment) == int(n)
        seen = 0
        for row in src:
            lits = list(map(int, row.split()))
            assert lits[-1] == 0 and any(a in assignment for a in lits[:-1])
            seen += 1
        assert seen == int(count)
    chosen = [t for i,t in enumerate(tiles, 1) if i in assignment]
    used = set()
    for t in chosen:
        points = footprint(t)
        assert len(points) == 5 and points.isdisjoint(used)
        used.update(points)
    uncovered = set(itertools.product(range(N), repeat=2)) - used
    assert uncovered == {p for p,i in holes.items() if i in assignment}
    counts = [len(uncovered.intersection(group)) for group in REGIONS]
    assert all(x <= cap for x,cap in zip(counts,caps)) and len(chosen) >= 215
    assert 5*len(chosen) + len(uncovered) == 1089 and len(uncovered) <= 14
    save(OUT/"witness.json", {"placements": chosen, "holes": sorted(uncovered), "region_counts": counts})
    return {"tiles": len(chosen), "holes": len(uncovered), "witness_sha256": digest(OUT/"witness.json")}


def replay(cnf, trace):
    sys.path.insert(0, str(BUNDLE.resolve()))
    from trim import trim
    raw, plain = Path("raw.lrat"), Path("trim.lrat")
    limit = min(6*1024**3, shutil.disk_usage(".").free - 2*1024**3)
    with gzip.open(trace, "rb") as source, raw.open("wb") as out:
        while block := source.read(1024*1024):
            if out.tell() + len(block) > limit:
                raise ValueError("terminal proof exceeds replay space")
            out.write(block)
    compressed = OUT/"trim.lrat.xz"
    summary = trim(raw, cnf, compressed)
    raw.unlink()
    with lzma.open(compressed, "rb") as src, plain.open("wb") as dst:
        shutil.copyfileobj(src, dst)
    result = subprocess.run(["node", "--max-old-space-size=4096", str(BUNDLE/"check_lrat.mjs"),
                             str(cnf), str(plain)], capture_output=True, text=True, timeout=360)
    (OUT/"replay.log").write_text(result.stdout + result.stderr)
    result.check_returncode()
    checked = json.loads(result.stdout)
    assert checked["empty"] is True and checked["derived"] > 0
    assert summary["cnf_sha256"] == digest(cnf) and summary["proof_sha256"] == digest(plain)
    return {"checker": checked, "trim": summary, "trim_xz_sha256": digest(compressed)}


def trace_limit():
    resource.setrlimit(resource.RLIMIT_FSIZE, (512*1024**2, 512*1024**2))


def run(index):
    OUT.mkdir(exist_ok=True)
    status = {"case": index, "status": "STARTED", "whole_root_solved": False,
              "official_checked": False, "runner_commit": os.environ["GITHUB_SHA"],
              "run_id": os.environ["GITHUB_RUN_ID"], "attempt": int(os.environ["GITHUB_RUN_ATTEMPT"])}
    result = OUT/"result.json"
    save(result, status)
    try:
        manifest = BUNDLE/"manifest.json"
        assert digest(manifest) == os.environ["BUNDLE_MANIFEST"]
        m = json.loads(manifest.read_text())
        assert m["source_commit"] == FROZEN and m["solver_commit"] == SOLVER
        assert m["runner_commit"] == os.environ["GITHUB_SHA"]
        assert all(digest(BUNDLE/name) == sha for name,sha in m["files"].items())
        cases = six_orbits()
        assert list(cases[index]) == m["cases"][index]
        caps = list(cases[index])
        status.update(caps=caps, input_manifest_sha256=digest(manifest), source_commit=FROZEN,
                      solver_binary_sha256=m["files"]["cadical"], checker_sha256=m["files"]["check_lrat.mjs"])
        save(result, status)
        cnf, tiles, holes = build(index, caps)
        assert digest(cnf) == m["cnf_sha256"][index]
        trace = OUT/"raw.lrat.gz"
        cadical = BUNDLE/"cadical"
        cadical.chmod(0o755)
        cmd = [str(cadical.resolve()), "--no-elim", "--no-chrono", f"--seed={330600+index}",
               "--lrat", "--no-binary", "-t", str(SECONDS), str(cnf), str(trace)]
        status.update(command=cmd, cnf_sha256=digest(cnf), trace_limit_bytes=512*1024**2)
        save(result, status)
        start = time.monotonic()
        with (OUT/"solver.log").open("wb") as out:
            try:
                code = subprocess.run(cmd, stdout=out, stderr=subprocess.STDOUT, timeout=SECONDS+45,
                                      preexec_fn=trace_limit).returncode
            except subprocess.TimeoutExpired:
                code = 124
        status.update(solver_exit=code, elapsed_seconds=time.monotonic()-start, solver_log_sha256=digest(OUT/"solver.log"))
        status["status"] = {0:"UNKNOWN", 10:"SAT_UNCHECKED", 20:"UNSAT_UNCHECKED", 124:"WALL_TIMEOUT",
                            -25:"FILE_LIMIT"}.get(code,"SOLVER_ERROR")
        if trace.exists():
            status.update(raw_gz_sha256=digest(trace), raw_gz_bytes=trace.stat().st_size,
                          raw_trace_path=trace.name)
        save(result, status)
        if code == 10:
            status.update(**witness(cnf, tiles, holes, caps), status="CHECKED_PHYSICAL_WITNESS")
        elif code == 20:
            status.update(**replay(cnf, trace), status="CHECKED_BRANCH_UNSAT")
        elif code in (0, 124, -25):
            status["incomplete_trace"] = True
        else:
            raise RuntimeError(f"solver exited {code}")
    except Exception as error:
        status["error"] = repr(error)
        if status["status"] == "STARTED":
            status["status"] = "PREPARATION_ERROR"
        raise
    finally:
        save(result, status)
        print(json.dumps(status), flush=True)


def summarize():
    cases = six_orbits()
    found = {}
    for path in Path("statuses").glob("*/result.json"):
        r = json.loads(path.read_text())
        i = r["case"]
        assert type(i) is int and 0 <= i < 43 and i not in found
        assert r["runner_commit"] == os.environ["GITHUB_SHA"]
        if r["status"] in {"CHECKED_BRANCH_UNSAT", "CHECKED_PHYSICAL_WITNESS"}:
            assert r["caps"] == list(cases[i]) and r["input_manifest_sha256"] == os.environ["BUNDLE_MANIFEST"]
        found[i] = r
    OUT.mkdir(exist_ok=True)
    rows = [found.get(i, {"case": i, "caps": list(c), "status":"MISSING"}) for i,c in enumerate(cases)]
    save(OUT/"coverage.json", {"cases": rows, "all_43_branches_checked_unsat":
         all(r["status"] == "CHECKED_BRANCH_UNSAT" for r in rows), "whole_root_solved": False,
         "official_checked": False, "runner_commit": os.environ["GITHUB_SHA"]})
    assert len(found) == 43, f"missing case receipts: {set(range(43)) - set(found)}"


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("mode", choices=("prepare","run","summarize"))
    parser.add_argument("case", nargs="?", type=int, choices=range(43))
    args = parser.parse_args()
    if args.mode == "prepare":
        prepare()
    elif args.mode == "run" and args.case is not None:
        run(args.case)
    elif args.mode == "summarize":
        summarize()
    else:
        parser.error("run requires a case index")
