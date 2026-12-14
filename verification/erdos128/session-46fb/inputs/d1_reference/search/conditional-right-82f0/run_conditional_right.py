"""Bounded conditional search for only the saved alpha=2/5 RIGHT child.

Session sess-20261211-2255-82f0; delegated within the claimed D1 scope.
Original graph/search/reconstruction credit: W9061604 and the contributors
at cab699ae1168696a0bef6ff3be234429737df6b2.  Parent owns the LEFT/global
search. This driver does not change any original input or search file.

EXTRA ASSUMPTION, in original labels:
    w3 + w4 + w5 + w6 + w8 + w10 + w11 <= 1/2.
No output of this driver is a full-domain theorem or a Lean verdict.
"""
from pathlib import Path
from fractions import Fraction as F
from datetime import datetime, timezone
import hashlib
import inspect
import json
import os
import signal
import sys
import time
import warnings


HERE = Path(__file__).resolve().parent
OWNED = HERE.parents[1]
SEARCH = OWNED / "search"
OUTPUT = HERE / "right-subtree.conditional.json"
PINS = {
    "search/complete_candidates.py": "14a72e5ce3f21aaf7e897a9f16b6c957c638f07b599e58fe982366e6d2641c1b",
    "search/recursive_complete.py": "8559f0b880dfbda748191880856475644a95923bd56a0df773d8c63fb8dbdbc1",
    "search/recursive_sos.py": "795b74c01cd0bf885df63aed677c666ad28a65641aea389c83b3603a26b24d3d",
    "inputs/rlt_search.py": "a959a8f0627ba3bd288ecb40dd63a62677b0940dfe7034a60b01c0576cf5445c",
    "inputs/verify.py": "28293ba0138b4609f4ba11358f3fc7457cfc444d990814feb2840e24f4fc3667",
    "search/alpha-2-5-priced-nodes/node-00001.json": "3343e04409008236560af834262f36f96243f0e21a2e7b5001908ba82fd36637",
}
LABELS = list(range(1, 13)) + [14]
HEAVY = [1, 2, 3, 4, 5, 6, 7, 9]
NORMAL = [0, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 0, 0]
INITIAL = [[[-x for x in NORMAL], "-1/2"]]
CONTEXT = {
    "kind": "CONDITIONAL_D1_ROOT_RIGHT_SUBTREE",
    "alpha": "2/5",
    "mask": 24574,
    "labels": LABELS,
    "heavy": HEAVY,
    "orientation": [],
    "initial_assumptions": INITIAL,
    "assumption_semantics": "Each [a,b] asserts a dot w >= b.",
    "extra_premise": "w3+w4+w5+w6+w8+w10+w11 <= 1/2",
    "full_domain_proved": False,
    "lean_acceptance": False,
}


def write_json(path, value):
    raw = (json.dumps(value, sort_keys=True, indent=2) + "\n").encode()
    path.write_bytes(raw)
    return hashlib.sha256(raw).hexdigest()


def replace_once(source, old, new):
    assert source.count(old) == 1, (old, source.count(old))
    return source.replace(old, new)


class Tee:
    def __init__(self, terminal, log):
        self.terminal, self.log = terminal, log

    def write(self, text):
        self.log.write(text)
        self.log.flush()
        return self.terminal.write(text)

    def flush(self):
        self.log.flush()
        self.terminal.flush()


def main():
    # No resume or other-root data are silently imported into this region.
    assert not OUTPUT.exists(), "Refusing to overwrite a completed conditional packet"
    assert not list(HERE.glob("right-subtree.conditional-nodes/*.json")), "Use a new directory for a new search"
    source_bindings = []
    for rel, expected in PINS.items():
        raw = (OWNED / rel).read_bytes()
        actual = hashlib.sha256(raw).hexdigest()
        assert actual == expected, (rel, actual)
        source_bindings.append({"path": rel, "bytes": len(raw), "sha256": actual})
    root = json.loads((SEARCH / "alpha-2-5-priced-nodes/node-00001.json").read_bytes())
    assert root["alpha"] == "2/5" and root["path"] == []
    assert root["split"] == [NORMAL, "1/2"]
    # Set before importing NumPy/SciPy. The original Engine also explicitly
    # sets its HiGHS instance to one thread; the high-level LP wrapper below
    # supplies the same setting.
    for name in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS",
                 "VECLIB_MAXIMUM_THREADS", "NUMEXPR_NUM_THREADS", "BLIS_NUM_THREADS"):
        os.environ[name] = "1"
    os.environ["E128_MAX_DEPTH"] = "63"  # relative to the right child
    os.environ["E128_SPLIT_MODE"] = "dual-capacity"
    os.environ.pop("E128_RESUME", None)
    sys.path.insert(0, str(SEARCH))
    sys.argv = [str(Path(__file__)), "--mask", "24574", "--heavy",
                ",".join(map(str, HEAVY)), "--alpha", "2/5", "--node-limit",
                "2000", "--output", str(OUTPUT)]
    import recursive_sos as s
    r, c = s.r, s.c
    from scipy.optimize import OptimizeWarning
    original_linprog = c.linprog

    def one_thread_linprog(*args, **kwargs):
        options = dict(kwargs.pop("options", {}) or {})
        options["threads"] = 1
        kwargs["options"] = options
        with warnings.catch_warnings():
            warnings.filterwarnings("ignore", message="Unrecognized options detected:.*threads.*", category=OptimizeWarning)
            return original_linprog(*args, **kwargs)

    c.linprog = one_thread_linprog
    c.complete_rlt = s.sos_rlt
    c.exact_rlt = s.exact_sos
    c.engine["certificate_tag"] = "q"
    assert c.args.alpha == F(2, 5) and not c.args.order
    assert c.engine["V"] == LABELS and sorted(c.engine["heavy"]) == HEAVY
    assert len(c.engine["M"]) == 20 and int(c.A.sum()) == 56

    # Transparent, narrow adaptation of the existing recursion. All numerical
    # leaf generation, candidate enumeration, exact reconstruction, and split
    # selection remain the pinned implementations. Only initialization,
    # conditional metadata, and the strict visit-count bound are changed.
    code = inspect.getsource(r.main)
    code = replace_once(code, "    e = c.Engine(args.alpha)\n",
                        "    e = c.Engine(args.alpha)\n"
                        "    for initial_a, initial_b in INITIAL:\n"
                        "        e.add(np.asarray(initial_a, dtype=int), F(initial_b))\n")
    code = replace_once(code, "    path = []\n", "    path = [[a.copy(), b] for a, b in INITIAL]\n")
    code = replace_once(code,
                        "    stats = {'nodes': 0, 'leaves': 0, 'max_depth': 0, 'square_splits': 0}\n",
                        "    stats = {'nodes': 0, 'leaves': 0, 'max_depth': 0, 'square_splits': 0, "
                        "'conditional_scope': 'root-right', 'initial_assumptions': INITIAL, 'full_domain_proved': False}\n")
    code = replace_once(code,
                        "        stats['nodes'] += 1\n        stats['max_depth'] = max(depth, stats['max_depth'])\n"
                        "        if stats['nodes'] > args.node_limit or depth > depth_limit:\n"
                        "            raise RuntimeError('bounded_search_limit')\n",
                        "        if stats['nodes'] >= args.node_limit or depth > depth_limit:\n"
                        "            raise RuntimeError('bounded_search_limit')\n"
                        "        stats['nodes'] += 1\n        stats['max_depth'] = max(depth, stats['max_depth'])\n")
    code = replace_once(code,
                        "        record = {'node': nodeid, 'depth': depth, 'alpha': str(args.alpha),\n",
                        "        record = {'conditional_scope': 'root-right', 'initial_assumptions': INITIAL, "
                        "'full_domain_proved': False, 'node': nodeid, 'depth': depth, 'global_depth': depth+1, 'alpha': str(args.alpha),\n")
    code = replace_once(code,
                        "args.output.write_text(json.dumps({'alpha': str(args.alpha), 'orientation': [], 'tree': tree}, separators=(',', ':')))",
                        "args.output.write_text(json.dumps(dict(CONTEXT, tree=tree), separators=(',', ':')))")
    code = replace_once(code, "status='exact_candidate'", "status='conditional_exact_candidate_unverified'")
    (HERE / "conditional-main-derived.py").write_bytes(code.encode())
    namespace = dict(vars(r), INITIAL=INITIAL, CONTEXT=CONTEXT)
    exec(compile(code, str(HERE / "conditional-main-derived.py"), "exec"), namespace)
    stamp = datetime.now(timezone.utc).isoformat()
    manifest = dict(CONTEXT, session_id="sess-20261211-2255-82f0", started_at_utc=stamp,
                    source_bindings=source_bindings, source_credit_commit="cab699ae1168696a0bef6ff3be234429737df6b2",
                    node_limit=2000, relative_depth_limit=63, global_depth_limit=64,
                    time_limit_seconds=1800, numerical_threads=1,
                    split_mode="dual-capacity", complete_root_split=root,
                    driver_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                    derived_main_sha256=hashlib.sha256(code.encode()).hexdigest(),
                    status="conditional_search_input_not_a_proof")
    write_json(HERE / "input.json", manifest)

    def stop(signum, frame):
        raise RuntimeError("conditional_time_limit" if signum == signal.SIGALRM else "conditional_interrupted")

    signal.signal(signal.SIGALRM, stop)
    signal.signal(signal.SIGINT, stop)
    signal.signal(signal.SIGTERM, stop)
    original_stdout, original_stderr = sys.stdout, sys.stderr
    started = time.perf_counter()
    with (HERE / "progress.log").open("w", buffering=1) as log:
        sys.stdout, sys.stderr = Tee(original_stdout, log), Tee(original_stderr, log)
        try:
            print(json.dumps(manifest, sort_keys=True), flush=True)
            signal.alarm(1800)
            exit_code = namespace["main"]()
        finally:
            signal.alarm(0)
            sys.stdout, sys.stderr = original_stdout, original_stderr
    status = dict(CONTEXT, finished_at_utc=datetime.now(timezone.utc).isoformat(),
                  elapsed_seconds=time.perf_counter()-started, exit_code=exit_code,
                  candidate_output_exists=OUTPUT.exists())
    summary_path = OUTPUT.parent / (OUTPUT.stem + "-summary.json")
    if summary_path.exists():
        status["search_summary"] = json.loads(summary_path.read_bytes())
    if OUTPUT.exists():
        raw = OUTPUT.read_bytes()
        status.update(candidate_bytes=len(raw), candidate_sha256=hashlib.sha256(raw).hexdigest())
    write_json(HERE / "run-status.json", status)
    print(json.dumps(status, sort_keys=True), flush=True)
    return exit_code


if __name__ == "__main__":
    raise SystemExit(main())
