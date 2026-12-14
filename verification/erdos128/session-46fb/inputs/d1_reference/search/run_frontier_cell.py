"""One explicitly assigned open conditional cell, using the pinned search.

Session sess-20261211-2255-82f0. This worker accepts only a hash-bound request
whose complete signed path is one OPEN cell in a frozen, authenticated RIGHT
frontier. It adds every path assumption explicitly. It neither claims a whole
domain result nor changes the original graph, search, or checker files.
Original engine credit: W9061604 and collaborators at cab699ae1168696a0bef6ff3be234429737df6b2.
"""
from pathlib import Path
from datetime import datetime, timezone
from fractions import Fraction as F
import argparse
import hashlib
import inspect
import json
import os
import signal
import sys
import time
import warnings

HERE = Path(__file__).resolve().parent
OWNED = HERE.parent
ROOT_NORMAL = [0, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 0, 0]
ROOT_RIGHT = [[-x for x in ROOT_NORMAL], "-1/2"]
PINS = {
    "search/complete_candidates.py": "14a72e5ce3f21aaf7e897a9f16b6c957c638f07b599e58fe982366e6d2641c1b",
    "search/recursive_complete.py": "8559f0b880dfbda748191880856475644a95923bd56a0df773d8c63fb8dbdbc1",
    "search/recursive_sos.py": "795b74c01cd0bf885df63aed677c666ad28a65641aea389c83b3603a26b24d3d",
    "inputs/rlt_search.py": "a959a8f0627ba3bd288ecb40dd63a62677b0940dfe7034a60b01c0576cf5445c",
    "inputs/verify.py": "28293ba0138b4609f4ba11358f3fc7457cfc444d990814feb2840e24f4fc3667",
}


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def write_json(path, value):
    raw = (json.dumps(value, sort_keys=True, indent=2) + "\n").encode()
    path.write_bytes(raw)
    return digest(raw)


def replace_once(code, old, new):
    assert code.count(old) == 1, (old, code.count(old))
    return code.replace(old, new)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--request", type=Path, required=True)
    cli.add_argument("--expected-sha256", required=True)
    args = cli.parse_args()
    request_raw = args.request.read_bytes()
    assert digest(request_raw) == args.expected_sha256
    request = json.loads(request_raw)
    assert request["session_id"] == "sess-20261211-2255-82f0"
    assert request["kind"] == "ASSIGNED_CONDITIONAL_D1_OPEN_FRONTIER_CELL"
    assert request["alpha"] == "2/5" and request["mask"] == 24574
    assert request["labels"] == list(range(1, 13)) + [14]
    assert request["heavy"] == [1, 2, 3, 4, 5, 6, 7, 9]
    assert request["orientation"] == [] and request["full_domain_proved"] is False
    prefix = request["initial_assumptions"]
    assert prefix[:1] == [ROOT_RIGHT] and 1 <= len(prefix) < 64
    for normal, rhs in prefix:
        assert len(normal) == 13 and all(type(x) is int for x in normal)
        assert str(F(rhs)) == rhs
    frontier_raw = (OWNED / request["frontier_path"]).read_bytes()
    assert digest(frontier_raw) == request["frontier_sha256"]
    frontier = json.loads(frontier_raw)
    assert frontier["full_domain_proved"] is False
    for field in ("alpha", "mask", "labels", "heavy", "orientation"):
        assert frontier[field] == request[field], field
    assert prefix in frontier["open_signed_paths"]
    registry_raw = (OWNED / request["assignment_registry_path"]).read_bytes()
    assert digest(registry_raw) == request["assignment_registry_sha256"]
    registry = json.loads(registry_raw)
    assert registry["frontier_sha256"] == request["frontier_sha256"]
    assert registry["session_id"] == request["session_id"]
    assignments = registry["assignments"]
    assert len({a["cell_id"] for a in assignments}) == len(assignments)
    for i, assignment in enumerate(assignments):
        ap = assignment["initial_assumptions"]
        assert ap in frontier["open_signed_paths"]
        for other in assignments[:i]:
            bp = other["initial_assumptions"]
            length = min(len(ap), len(bp))
            assert ap[:length] != bp[:length], "Assigned cells must be distinct and prefix-free"
    selected = [a for a in assignments if a["cell_id"] == request["cell_id"]]
    assert len(selected) == 1 and selected[0]["initial_assumptions"] == prefix
    assert selected[0]["output_directory"] == request["output_directory"]
    outdir = OWNED / request["output_directory"]
    assert outdir.resolve().is_relative_to(OWNED.resolve())
    assert not outdir.exists(), "Each worker requires a fresh dedicated output directory"
    outdir.mkdir(parents=True)
    output = outdir / "candidate.json"
    assert not output.exists() and not list(outdir.glob("candidate-nodes/*.json"))
    bindings = []
    for rel, expected in PINS.items():
        raw = (OWNED / rel).read_bytes()
        assert digest(raw) == expected, rel
        bindings.append({"path": rel, "sha256": expected, "bytes": len(raw)})
    budget = request["node_limit"]
    duration = request["time_limit_seconds"]
    assert type(budget) is int and 1 <= budget <= 5000
    assert type(duration) is int and 1 <= duration <= 1800
    for name in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS",
                 "VECLIB_MAXIMUM_THREADS", "NUMEXPR_NUM_THREADS", "BLIS_NUM_THREADS"):
        os.environ[name] = "1"
    os.environ["E128_MAX_DEPTH"] = str(64 - len(prefix))
    os.environ["E128_SPLIT_MODE"] = "dual-capacity"
    os.environ.pop("E128_RESUME", None)
    sys.path.insert(0, str(HERE))
    sys.argv = [__file__, "--alpha", "2/5", "--mask", "24574", "--heavy",
                "1,2,3,4,5,6,7,9", "--node-limit", str(budget), "--output", str(output)]
    import recursive_sos as s
    from scipy.optimize import OptimizeWarning
    r, c = s.r, s.c
    original_linprog = c.linprog

    def one_thread_linprog(*aa, **kw):
        options = dict(kw.pop("options", {}) or {})
        options["threads"] = 1
        with warnings.catch_warnings():
            warnings.filterwarnings("ignore", message="Unrecognized options detected:.*threads.*", category=OptimizeWarning)
            return original_linprog(*aa, options=options, **kw)

    c.linprog = one_thread_linprog
    c.complete_rlt = s.sos_rlt
    c.exact_rlt = s.exact_sos
    c.engine["certificate_tag"] = "q"
    assert c.args.alpha == F(2, 5) and not c.args.order
    assert c.engine["V"] == request["labels"]
    assert len(c.engine["M"]) == 20 and int(c.A.sum()) == 56
    context = {k: request[k] for k in ("session_id", "alpha", "mask", "labels", "heavy", "orientation", "initial_assumptions", "full_domain_proved")}
    context.update(kind="CONDITIONAL_D1_FRONTIER_SUBTREE", lean_acceptance=False,
                   request_sha256=args.expected_sha256, cell_id=request["cell_id"])
    code = inspect.getsource(r.main)
    code = replace_once(code, "    e = c.Engine(args.alpha)\n",
                        "    e = c.Engine(args.alpha)\n"
                        "    for initial_a, initial_b in INITIAL:\n"
                        "        e.add(np.asarray(initial_a, dtype=int), F(initial_b))\n")
    code = replace_once(code, "    path = []\n", "    path = [[a.copy(), b] for a, b in INITIAL]\n")
    code = replace_once(code,
                        "        stats['nodes'] += 1\n        stats['max_depth'] = max(depth, stats['max_depth'])\n"
                        "        if stats['nodes'] > args.node_limit or depth > depth_limit:\n"
                        "            raise RuntimeError('bounded_search_limit')\n",
                        "        if stats['nodes'] >= args.node_limit or depth > depth_limit:\n"
                        "            raise RuntimeError('bounded_search_limit')\n"
                        "        stats['nodes'] += 1\n        stats['max_depth'] = max(depth, stats['max_depth'])\n")
    code = replace_once(code,
                        "args.output.write_text(json.dumps({'alpha': str(args.alpha), 'orientation': [], 'tree': tree}, separators=(',', ':')))",
                        "args.output.write_text(json.dumps(dict(CONTEXT, subtree=tree), separators=(',', ':')))")
    code = replace_once(code, "status='exact_candidate'", "status='conditional_exact_candidate_unverified'")
    (outdir / "derived-main.py").write_text(code)
    namespace = dict(vars(r), INITIAL=prefix, CONTEXT=context)
    exec(compile(code, str(outdir / "derived-main.py"), "exec"), namespace)
    manifest = dict(context, started_at_utc=datetime.now(timezone.utc).isoformat(),
                    source_bindings=bindings, node_limit=budget, time_limit_seconds=duration,
                    numerical_threads=1, derived_main_sha256=digest(code.encode()),
                    worker_sha256=digest(Path(__file__).read_bytes()), request=request)
    write_json(outdir / "input.json", manifest)

    def stop(signum, frame):
        raise RuntimeError("frontier_cell_time_limit" if signum == signal.SIGALRM else "frontier_cell_interrupted")

    signal.signal(signal.SIGALRM, stop)
    signal.signal(signal.SIGINT, stop)
    signal.signal(signal.SIGTERM, stop)
    old_stdout, old_stderr = sys.stdout, sys.stderr
    start = time.perf_counter()
    with (outdir / "progress.log").open("w", buffering=1) as log:
        sys.stdout = sys.stderr = log
        try:
            print(json.dumps(manifest, sort_keys=True), flush=True)
            signal.alarm(duration)
            exit_code = namespace["main"]()
        finally:
            signal.alarm(0)
            sys.stdout, sys.stderr = old_stdout, old_stderr
    status = dict(context, finished_at_utc=datetime.now(timezone.utc).isoformat(),
                  elapsed_seconds=time.perf_counter() - start, exit_code=exit_code,
                  candidate_exists=output.exists())
    summary = outdir / "candidate-summary.json"
    if summary.exists():
        status["search_summary"] = json.loads(summary.read_bytes())
    if output.exists():
        raw = output.read_bytes()
        status.update(candidate_sha256=digest(raw), candidate_bytes=len(raw))
    write_json(outdir / "run-status.json", status)
    print(json.dumps(status, sort_keys=True), flush=True)
    return exit_code


if __name__ == "__main__":
    raise SystemExit(main())
