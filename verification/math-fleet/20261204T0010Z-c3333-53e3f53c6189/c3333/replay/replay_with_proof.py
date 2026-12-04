#!/usr/bin/env python3
"""Bounded CaDiCaL300 replay of the exact frozen CNF, retaining raw proof bytes.

No assumptions or additional clauses are supplied. The artifact is a solver
trace until a separate checker accepts it. This never claims a full solution.
"""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
import hashlib
import importlib.metadata
import json
from pathlib import Path
import platform
import shutil
import sys
import tempfile
import time

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "review-deps"))
(HERE / "tmp").mkdir(exist_ok=True)
tempfile.tempdir = str(HERE / "tmp")

import pysolvers
from pysat.formula import CNF
from pysat.solvers import Solver

EXPECTED_CNF = "83be4fa72fd7888a6969e7b51327f42ec8f9a302f2052955ad7c01e83268871a"


def digest(path: Path) -> str:
    value = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            value.update(block)
    return value.hexdigest()


def save(name: str, record: object) -> None:
    path = HERE / name
    temporary = path.with_suffix(path.suffix + ".new")
    temporary.write_text(json.dumps(record, indent=2) + "\n")
    temporary.replace(path)


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--seconds", type=int, default=900)
    args = parser.parse_args()
    cnf_path = HERE / "complete-c3333.cnf"
    assert digest(cnf_path) == EXPECTED_CNF
    cnf = CNF(from_file=str(cnf_path))
    assert cnf.nv == 18642 and len(cnf.clauses) == 352737
    proof_path = HERE / "complete-c3333.drat"
    start = time.monotonic()
    started_utc = datetime.now(timezone.utc).isoformat()
    calls = 0
    status = None
    receipt = {"started_utc": started_utc, "seconds_budget": args.seconds,
               "budget_semantics": "Wall clock checked between 10000-conflict limited calls; one call may overrun.",
               "python": sys.version, "platform": platform.platform(),
               "python_sat_version": importlib.metadata.version("python-sat"),
               "solver": "cadical300", "solver_version": "CaDiCaL 3.0.0 (PySAT backend)",
               "pysolvers_module": str(Path(pysolvers.__file__).resolve()),
               "pysolvers_sha256": digest(Path(pysolvers.__file__)),
               "runner_sha256": digest(Path(__file__)),
               "cnf_path": str(cnf_path), "cnf_sha256": EXPECTED_CNF,
               "cnf_variables": cnf.nv, "cnf_clauses": len(cnf.clauses),
               "parameters": {"seed": 0, "with_proof": True, "conflicts_per_call": 10000},
               "assumptions": [], "extra_clauses": [],
               "invocation": [sys.executable, str(Path(__file__).resolve()), "--seconds", str(args.seconds)],
               "proof_extraction": "PySAT source-backed raw binary extraction: flushpr(backend.prfp), seek backend.prfile to zero, stream bytes without strip or binary-to-text conversion.",
               "proof_checked": False, "official_checked": False,
               "full_root_solved": False,
               "scope": "Uncertified solver replay of the strengthened C3333X3 branch only."}
    save("replay-input.json", receipt)
    print(json.dumps({"status": "STARTED", "cnf_sha256": EXPECTED_CNF, "seconds_budget": args.seconds}), flush=True)
    next_report = start
    with Solver(name="cadical300", bootstrap_with=cnf.clauses,
                use_timer=True, with_proof=True) as solver:
        solver.configure({"seed": 0})
        while time.monotonic() < start + args.seconds:
            solver.conf_budget(10000)
            status = solver.solve_limited()
            calls += 1
            now = time.monotonic()
            if now >= next_report or status is not None:
                backend = solver.solver
                pysolvers.flushpr(backend.prfp)
                progress = {"status": "UNKNOWN" if status is None else ("SAT_REPORTED" if status else "UNSAT_REPORTED"),
                            "elapsed_seconds": now - start, "limited_calls": calls,
                            "solver_stats": solver.accum_stats(),
                            "proof_bytes_so_far": backend.prfile.seek(0, 2),
                            "cnf_sha256": EXPECTED_CNF,
                            "updated_utc": datetime.now(timezone.utc).isoformat()}
                save("replay-progress.json", progress)
                print(json.dumps(progress), flush=True)
                next_report = now + 30
            if status is not None:
                break
        backend = solver.solver
        pysolvers.flushpr(backend.prfp)
        backend.prfile.seek(0)
        with proof_path.open("wb") as output:
            shutil.copyfileobj(backend.prfile, output, 1024 * 1024)
        stats = solver.accum_stats()
        if status is True:
            model = set(solver.get_model())
            assert all(any(lit in model for lit in clause) for clause in cnf.clauses)
            save("sat-assignment.json", sorted(model, key=abs))
    result = {**receipt, "finished_utc": datetime.now(timezone.utc).isoformat(),
              "elapsed_seconds": time.monotonic() - start,
              "status": "UNKNOWN" if status is None else ("SAT_ASSIGNMENT_VERIFIED" if status else "UNSAT_REPORTED_WITH_TRACE"),
              "limited_calls": calls, "solver_stats": stats,
              "proof_path": str(proof_path), "proof_bytes": proof_path.stat().st_size,
              "proof_sha256": digest(proof_path), "proof_format": "binary DRAT (CaDiCaL raw trace)",
              "proof_checked": False, "official_checked": False,
              "full_root_solved": False,
              "scope": "Trace availability does not certify UNSAT; separate checker and strengthened-CNF semantic bridges still required."}
    save("replay-result.json", result)
    print(json.dumps(result), flush=True)


if __name__ == "__main__":
    main()
