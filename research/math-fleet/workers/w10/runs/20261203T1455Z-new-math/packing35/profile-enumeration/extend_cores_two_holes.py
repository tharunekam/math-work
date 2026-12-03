"""Bounded, independent extension of three-hole clauses to all two-hole cases.

Only a retained partial interface core and the complete 289-bit hole set are
assumed. Other shared tiles stay free. No master clauses or profile blockers
are supplied to either solver. This is computational evidence, not a kernel
certificate. Existing strategy and oracle modules are read only.
"""
from collections import Counter
from datetime import datetime, timezone
from pathlib import Path
import argparse
import gzip
import hashlib
import json
import os
import signal
import subprocess
import sys
import time

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parent
PACKING = ROOT.parent
STRATEGY = PACKING / "strategy"
SOURCE = PACKING / "source-audit"
OLD = PACKING / "lean-audit/core-strengthening/20261203T162653Z/ready-clauses.jsonl"
OLD_SHA = "40514c018872781b0e0935e23791b3f5bcdd5d4c2b6bf28b3e9f369673a5d5af"
OLD_Q_SHA = [
    "f244c844477df73bad7d534519c6e992aedb6ef6e81b0c45e8b008f5f215c240",
    "2a7cebdbf2fae3693c7c760b21a070c287e6832af0344e074accd170ff83bafe",
    "79d0af1e0561dbd5e36cd4ec72a76cd9c93c28faabbafde172596f5dff75203c",
    "a301d13c33caeb4134be96a8f1c5a6ab026469fca0c801845914478de957c0de",
]


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def save(path, value):
    temp = path.with_suffix(path.suffix + ".new")
    temp.write_text(json.dumps(value, indent=2) + "\n")
    temp.replace(path)


def worker(args):
    started = time.monotonic()
    deadline = started + args.seconds
    output = Path(args.output)
    large = Path(args.large)
    source_paths = [STRATEGY / name for name in (
        "general_quadrant_oracle.py", "general_interface_model.py", "frame_cuts.py",
        "interface_model.py", "quadrant_oracle.py", "signed_model.py")]
    source_paths += [SOURCE / "release-0937" / name for name in
                     ("prior_model.py", "local-controls.json")]
    source_hashes = {str(p): sha(p) for p in source_paths}
    assert sha(OLD) == OLD_SHA
    rows = [json.loads(line) for line in OLD.read_text().splitlines()]
    assert len(rows) == 312
    rows = sorted(enumerate(rows, 1), key=lambda p: (len(p[1]["core"]), p[1]["quadrant"], p[0]))
    sys.path.insert(0, "/tmp/w10-180210011b6a-packing/python-sat")
    sys.path.insert(0, str(STRATEGY))
    import pysat
    from pysat.solvers import Solver
    import general_interface_model as general
    import quadrant_oracle as old_oracle
    from general_quadrant_oracle import GeneralQuadrantOracle
    import signed_model as m

    model = general.build()
    old_model = old_oracle.interface.build()
    assert model["tiles"] == old_model["tiles"] and len(model["tiles"]) == 756
    old_shell = object.__new__(old_oracle.QuadrantOracle)
    old_shell.model = old_model
    assert [old_shell._build(q)["cnf_sha256"] for q in range(4)] == OLD_Q_SHA
    shell = object.__new__(GeneralQuadrantOracle)
    shell.model = model
    parts = [shell._build(q) for q in range(4)]
    patterns = [[r for r in model["flags"][q] if r["hole_count"] == 2] for q in range(4)]
    assert all([r["catalog_index"] for r in local] == [26, 27, 230, 231] for local in patterns)
    for source_line, row in rows:
        q = row["quadrant"]
        assert row["pattern_free"] and row["primary_status"] == row["independent_replay"] == "UNSAT"
        assert row["quadrant_cnf_sha256"] == OLD_Q_SHA[q]
        assert row["clause"] == [-lit for lit in row["core"]]
        assert len({abs(lit) for lit in row["core"]}) == len(row["core"])
        assert all(abs(lit) in parts[q]["interface_ids"] for lit in row["core"])

    prerequisites = {}
    for name in ("catalog-replay-receipt.json", "remaining-lemmas-replay-receipt.json"):
        path = SOURCE / name
        prerequisites[name] = {"path": str(path), "sha256": sha(path)}
    catalog_receipt = json.loads((SOURCE / "catalog-replay-receipt.json").read_text())
    prior_receipt = json.loads((SOURCE / "remaining-lemmas-replay-receipt.json").read_text())
    assert catalog_receipt["empty_clause_verified"] and catalog_receipt["two_hole_patterns"] == 4
    assert catalog_receipt["three_hole_patterns"] == 658
    corner9 = next(case for case in prior_receipt["cases"] if case["label"] == "corner9-proof")
    assert corner9["verified"]
    prerequisites["catalog_cnf_sha256"] = catalog_receipt["cnf_sha256"]
    prerequisites["corner9_cnf_sha256"] = corner9["cnf_sha256"]
    prerequisites["three_hole_cores"] = {"path": str(OLD), "sha256": OLD_SHA,
                                        "method": "CaDiCaL300 plus independent MiniSat22 replay"}
    prerequisites["logical_chain"] = [
        "Physical corner has at least two holes, by corner9.",
        "Every two- or three-hole corner is one of the complete 4+658 catalog patterns.",
        "The original retained tile core excludes all 658 three-hole patterns.",
        "New bounded dual-solver checks exclude this partial tile core under each of four exact two-hole sets.",
        "Consequently a physical corner satisfying this tile core must have at least four holes.",
    ]

    report = {
        "schema": "a214294-two-hole-core-extension-v1",
        "started_at_utc": datetime.now(timezone.utc).isoformat(),
        "wall_budget_seconds": args.seconds, "primary_conflict_budget": args.conflicts,
        "independent_conflict_budget": args.replay_conflicts,
        "primary_solver": "cadical300", "independent_solver": "minisat22", "pysat_version": pysat.__version__,
        "source_sha256": source_hashes,
        "source_cores": str(OLD), "source_cores_sha256": OLD_SHA,
        "general_master_cnf_sha256": general.cnf_hash(model),
        "master_clauses_in_oracle": False, "profile_blocks_in_oracle": False,
        "other_interface_tiles_free": True,
        "quadrants": [{"quadrant": q, "variables": part["variables"], "clauses": len(part["clauses"]),
                       "cnf_sha256": part["cnf_sha256"], "two_hole_patterns": patterns[q],
                       "at_least_four_guard": model["quadrant_count_bits"][q][3]}
                      for q, part in enumerate(parts)],
        "prerequisites": prerequisites, "ready_count": 0, "attempted_cores": 0,
        "case_status_counts": {}, "positive_geometry_controls": [],
        "formal_proof_certificate_available": False, "full_root_accepted": False,
    }

    # Known physical witnesses demonstrate each base/fixed-hole case is
    # consistent without trusting a solver. Convert source x/y signed arms
    # explicitly to row/column and reflect to each board quadrant.
    controls = json.loads((SOURCE / "release-0937/local-controls.json").read_text())
    all_cells = {frozenset(m.baseline.cells(t)): t for t in m.baseline.PYRAMIDS}
    tile_ids = {tile: v for v, tile in enumerate(model["tiles"], 1)}
    for q, part in enumerate(parts):
        private_ids = {tile: v for v, tile in part["internal_vars"].items()}
        for row in patterns[q]:
            codes, raw_tiles = controls[row["catalog_index"]]
            chosen = []
            for c, r, dc, dr in raw_tiles:
                points = {(r + k * dr, c) for k in range(3)} | {(r, c + k * dc) for k in range(3)}
                reflected = frozenset((34 - rr if q >= 2 else rr, 34 - cc if q % 2 else cc)
                                      for rr, cc in points)
                chosen.append(all_cells[reflected])
            holes = set(map(tuple, row["holes"]))
            true = {model["holes"][p] for p in holes}
            true.update(tile_ids[t] if t in tile_ids else private_ids[t] for t in chosen)
            used = set()
            for tile in chosen:
                cells = m.baseline.cells(tile)
                assert used.isdisjoint(cells)
                used |= cells
            assert m.QUADS[q] - used == holes
            assert all(any((lit > 0) == (abs(lit) in true) for lit in clause) for clause in part["clauses"])
            report["positive_geometry_controls"].append({"quadrant": q, "catalog_index": row["catalog_index"],
                                                        "status": "PASS", "tiles": len(chosen)})
    assert len(report["positive_geometry_controls"]) == 16
    save(output / "input.json", report)

    primaries = [Solver(name="cadical300", bootstrap_with=p["clauses"], use_timer=True) for p in parts]
    verifiers = [Solver(name="minisat22", bootstrap_with=p["clauses"], use_timer=True) for p in parts]
    for solver in primaries:
        solver.configure({"seed": 0})
    case_counts = Counter()
    ready_by_q = Counter()
    attempted = 0
    ready_count = 0
    complete_count = 0

    def limited(solver, assumptions, conflicts):
        if time.monotonic() >= deadline:
            return {"status": "UNKNOWN_TIME_LIMIT", "seconds": 0.0}
        solver.conf_budget(conflicts)
        begin = time.monotonic()
        status = solver.solve_limited(assumptions=assumptions)
        answer = {"status": "UNKNOWN" if status is None else "SAT" if status else "UNSAT",
                  "seconds": time.monotonic() - begin}
        if status is False:
            core = solver.get_core()
            assert core is not None and set(core) <= set(assumptions)
            assert len(core) == len(set(core))
            answer["returned_core"] = core
        return answer

    try:
        with (output / "attempts.jsonl").open("w") as attempts, \
             (output / "ready-clauses.jsonl").open("w") as ready, \
             gzip.open(large / "sat-witnesses.jsonl.gz", "wt", compresslevel=1) as witnesses:
            for source_line, row in rows:
                if time.monotonic() >= deadline:
                    break
                q = row["quadrant"]
                part = parts[q]
                cases = []
                for pattern in patterns[q]:
                    holes = set(map(tuple, pattern["holes"]))
                    hole_literals = [model["holes"][p] if p in holes else -model["holes"][p]
                                     for p in sorted(m.QUADS[q])]
                    assumptions = row["core"] + hole_literals
                    assert len(hole_literals) == 289 and sum(lit > 0 for lit in hole_literals) == 2
                    assert len({abs(lit) for lit in assumptions}) == len(assumptions)
                    primary = limited(primaries[q], assumptions, args.conflicts)
                    case = {"catalog_index": pattern["catalog_index"], "holes": pattern["holes"],
                            "assumptions": assumptions, "primary": primary, "ready": False}
                    if primary["status"] == "UNSAT":
                        # Replay the original partial tile core plus all holes,
                        # not a completed boundary or some stronger assignment.
                        replay = limited(verifiers[q], assumptions, args.replay_conflicts)
                        case["independent"] = replay
                        assert replay["status"] != "SAT", "Independent solver disagreement"
                        case["ready"] = replay["status"] == "UNSAT"
                    elif primary["status"] == "SAT":
                        assignment = primaries[q].get_model()
                        signed = set(assignment)
                        assert all(lit in signed for lit in assumptions)
                        assert all(any(lit in signed for lit in clause) for clause in part["clauses"])
                        selected_shared = [v for v in part["interface_ids"] if v in signed]
                        selected_private = [v for v in part["internal_vars"] if v in signed]
                        tiles = [model["tiles"][v - 1] for v in selected_shared]
                        tiles += [part["internal_vars"][v] for v in selected_private]
                        used = set()
                        for tile in tiles:
                            inside = m.baseline.cells(tile) & m.QUADS[q]
                            assert used.isdisjoint(inside)
                            used |= inside
                        assert used == m.QUADS[q] - holes
                        witnesses.write(json.dumps({"source_line": source_line, "quadrant": q,
                            "catalog_index": pattern["catalog_index"], "core": row["core"],
                            "holes": pattern["holes"], "shared_ids": selected_shared,
                            "internal_ids": selected_private, "tiles": tiles,
                            "scope": "Exact quadrant only; collisions outside quadrant were not constrained",
                            "cnf_and_assumptions_checked": True}, separators=(",", ":")) + "\n")
                        case["sat_geometry_checked"] = True
                    case_counts[primary["status"]] += 1
                    if "independent" in case:
                        case_counts["replay_" + case["independent"]["status"]] += 1
                    cases.append(case)
                    if time.monotonic() >= deadline:
                        break
                attempted += 1
                complete = len(cases) == 4 and all(c["ready"] for c in cases)
                complete_count += len(cases) == 4
                attempt = {"source_line": source_line, "source_parent_id": row["source_parent_id"],
                           "quadrant": q, "core": row["core"], "cases": cases,
                           "all_four_cases_independently_unsat": complete}
                attempts.write(json.dumps(attempt, separators=(",", ":")) + "\n")
                attempts.flush()
                if complete:
                    guard = model["quadrant_count_bits"][q][3]
                    record = {"kind": "at-most-three-hole-tile-core", "source_line": source_line,
                              "source_parent_id": row["source_parent_id"], "quadrant": q,
                              "core": row["core"], "tile_clause": row["clause"],
                              "guard_literal": guard, "guard_semantics": "quadrant has at least four holes",
                              "clause": [guard] + row["clause"],
                              "general_quadrant_cnf_sha256": part["cnf_sha256"],
                              "general_master_cnf_sha256": report["general_master_cnf_sha256"],
                              "source_three_hole_cores_sha256": OLD_SHA,
                              "exact_two_hole_catalog_indices": [26, 27, 230, 231],
                              "two_hole_cases": [{"catalog_index": c["catalog_index"],
                                  "primary_status": c["primary"]["status"],
                                  "independent_status": c["independent"]["status"]} for c in cases],
                              "prerequisite_receipts": prerequisites,
                              "formal_proof_certificate_available": False, "full_root_accepted": False}
                    ready.write(json.dumps(record, separators=(",", ":")) + "\n")
                    ready.flush()
                    ready_count += 1
                    ready_by_q[q] += 1
                if attempted % 20 == 0:
                    progress = {"attempted_cores": attempted, "ready_count": ready_count,
                                "case_status_counts": dict(case_counts), "seconds": time.monotonic() - started}
                    save(output / "progress.json", progress)
                    print(json.dumps(progress), flush=True)
        report["solver_statistics"] = {
            "primary": [s.accum_stats() for s in primaries],
            "independent": [s.accum_stats() for s in verifiers],
        }
    finally:
        for solver in primaries + verifiers:
            solver.delete()
    report.update(status="COMPLETED" if attempted == len(rows) and complete_count == len(rows) else "UNKNOWN_TIME_LIMIT",
                  attempted_cores=attempted, fully_attempted_cores=complete_count, input_cores=len(rows),
                  ready_count=ready_count, ready_by_quadrant=dict(ready_by_q), case_status_counts=dict(case_counts),
                  elapsed_seconds=time.monotonic() - started,
                  finished_at_utc=datetime.now(timezone.utc).isoformat(),
                  ready_sha256=sha(output / "ready-clauses.jsonl"),
                  attempts_sha256=sha(output / "attempts.jsonl"),
                  sat_witnesses=str(large / "sat-witnesses.jsonl.gz"),
                  sat_witnesses_sha256=sha(large / "sat-witnesses.jsonl.gz"),
                  sources_unchanged=all(sha(Path(p)) == digest for p, digest in source_hashes.items()))
    assert report["sources_unchanged"]
    save(output / "result.json", report)
    print(json.dumps({k: report[k] for k in ("status", "attempted_cores", "ready_count", "ready_by_quadrant",
                                          "case_status_counts", "elapsed_seconds", "ready_sha256")}), flush=True)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--worker", action="store_true")
    parser.add_argument("--seconds", type=float, default=110)
    parser.add_argument("--conflicts", type=int, default=5000)
    parser.add_argument("--replay-conflicts", type=int, default=5000)
    parser.add_argument("--output")
    parser.add_argument("--large")
    args = parser.parse_args()
    if args.worker:
        worker(args)
        return
    stamp = datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%SZ")
    output = ROOT / ("two-hole-extension-" + stamp)
    large = Path("/tmp/w10-180210011b6a-packing/profile-enumeration") / ("two-hole-extension-" + stamp)
    output.mkdir()
    large.mkdir(parents=True)
    save(ROOT / "TWO_HOLE_EXTENSION_LATEST.json", {"output": str(output), "large": str(large)})
    command = [sys.executable, "-B", str(Path(__file__).resolve()), "--worker", "--seconds", str(args.seconds),
               "--conflicts", str(args.conflicts), "--replay-conflicts", str(args.replay_conflicts),
               "--output", str(output), "--large", str(large)]
    started = time.monotonic()
    timed_out = False
    with (output / "run.log").open("w") as log:
        process = subprocess.Popen(command, stdout=log, stderr=subprocess.STDOUT, start_new_session=True)
        try:
            code = process.wait(timeout=args.seconds + 7)
        except subprocess.TimeoutExpired:
            timed_out = True
            os.killpg(process.pid, signal.SIGTERM)
            try:
                code = process.wait(timeout=2)
            except subprocess.TimeoutExpired:
                os.killpg(process.pid, signal.SIGKILL)
                code = process.wait()
    record = {"worker_exit_code": code, "timed_out": timed_out, "elapsed_seconds": time.monotonic() - started,
              "output": str(output), "large": str(large), "command": command,
              "script_sha256": sha(Path(__file__))}
    save(output / "supervisor.json", record)
    print(json.dumps(record), flush=True)
    print((output / "run.log").read_text()[-6000:], flush=True)
    if code:
        raise SystemExit(code if code > 0 else 1)


if __name__ == "__main__":
    main()
