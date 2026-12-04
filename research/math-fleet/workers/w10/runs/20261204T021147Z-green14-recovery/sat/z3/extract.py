"""Run the installed Z3 SAT tactic on DIMACS. Save its textual DRAT trace."""
import argparse
import collections
import ctypes
import gzip
import hashlib
import json
import os
from pathlib import Path
import resource
import threading
import time


def dimacs(path):
    clauses = []
    pending = []
    count = None
    for line in path.read_text().splitlines():
        line = line.strip()
        if not line or line.startswith("c"):
            continue
        if line.startswith("p "):
            _, kind, nvars, count = line.split()
            assert kind == "cnf"
            nvars, count = int(nvars), int(count)
            continue
        for value in map(int, line.split()):
            if value:
                assert 1 <= abs(value) <= nvars
                pending.append(value)
            else:
                clauses.append(tuple(pending))
                pending = []
    assert not pending and len(clauses) == count
    return nvars, clauses


def sexpr(clause):
    names = [f"v{x}" if x > 0 else f"(not v{-x})" for x in clause]
    if not names:
        return "false"
    return names[0] if len(names) == 1 else "(or " + " ".join(names) + ")"


def run(cnf, folder, seconds, compress=False):
    folder.mkdir(exist_ok=True, parents=True)
    name = "native.drat" + (".gz" if compress else "")
    trace = (folder / name).resolve()
    assert not trace.exists(), "Use a new output directory to preserve the earlier trace"
    limit = 100 * 1024**2
    resource.setrlimit(resource.RLIMIT_FSIZE, (limit, limit))
    nvars, clauses = dimacs(cnf)
    # One existing positive unit immediately implies this clause by RUP. Emitting
    # it first allocates internal SAT variables in DIMACS order. The normalized
    # proof treats this clause as a derived clause, never an additional axiom.
    anchor = tuple(range(1, nvars + 1))
    unit = next((c[0] for c in clauses if len(c) == 1 and c[0] > 0), None)
    if unit is None:
        raise ValueError("The identity-ordering clause needs a positive unit in the input")
    z = ctypes.CDLL("libz3.so.4")
    P, S = ctypes.c_void_p, ctypes.c_char_p

    def call(name, result, arguments, *values):
        fn = getattr(z, "Z3_" + name)
        fn.restype = result
        fn.argtypes = arguments
        return fn(*values)

    cfg = call("mk_config", P, [])
    ctx = call("mk_context", P, [P], cfg)
    call("del_config", None, [P], cfg)
    drat_out = trace
    trace_capped = False
    if compress:
        drat_out = folder.resolve() / "trace.fifo"
        os.mkfifo(drat_out, mode=0o600)
        def pack():
            nonlocal trace_capped
            with open(drat_out, "rb") as src, trace.open("wb") as file:
                with gzip.GzipFile(fileobj=file, mode="wb", compresslevel=1) as dst:
                    while chunk := src.read(1024*1024):
                        dst.write(chunk)
                        if file.tell() >= limit - 2 * 1024**2:
                            trace_capped = True
                            break
                if trace_capped:
                    while src.read(1024*1024):
                        pass
        worker = threading.Thread(target=pack, daemon=True)
        worker.start()
    options = [
        f"(set-option :timeout {seconds * 1000})",
        f'(set-option :sat.drat.file "{drat_out}")',
        "(set-option :sat.drat.binary false)",
        "(set-option :sat.elim_vars false)",
    ]
    inputs = [f"(declare-const v{i} Bool)" for i in anchor]
    inputs.extend(f"(assert {sexpr(c)})" for c in [anchor, *clauses])
    script = "\n".join(options + inputs + ["(check-sat-using sat)"])
    start = time.monotonic()
    status = call("eval_smtlib2_string", S, [P, S], ctx, script.encode()).decode().strip()
    reason = call("eval_smtlib2_string", S, [P, S], ctx, b"(get-info :reason-unknown)").decode().strip() if status == "unknown" else None
    if status == "sat":
        model = call("eval_smtlib2_string", S, [P, S], ctx, b"(get-model)").decode()
        (folder / "model.smt2").write_text(model)
    call("del_context", None, [P], ctx)
    if compress:
        worker.join(10)
        if worker.is_alive():
            raise RuntimeError("The trace writer did not close after the solver")
        drat_out.unlink()
    elapsed = time.monotonic() - start
    orig = {tuple(sorted(c)) for c in clauses}
    kinds = collections.Counter()
    bad_inputs = []
    last_empty = False
    trace_io = gzip.open if compress else open
    normalized_name = "normalized.drat" + (".gz" if compress else "")
    normalized_path = folder / normalized_name
    save_normalized = status == "unsat" and not trace_capped
    normalized_output = trace_io(normalized_path, "wt") if save_normalized else open(os.devnull, "w")
    with trace_io(trace, "rt") as src, normalized_output as out:
        for line in src:
            parts = line.split()
            if not parts:
                continue
            prefix = parts[0]
            if prefix == "c":
                continue
            if prefix == "i":
                assert parts[-1] == "0"
                lits = tuple(int(v) for v in parts[1:-1])
                if tuple(sorted(lits)) in orig:
                    kinds["input_exact"] += 1
                elif lits == anchor:
                    kinds["input_entailed_by_unit"] += 1
                    out.write(" ".join(parts[1:]) + "\n")
                else:
                    kinds["input_needs_independent_RUP"] += 1
                    if len(bad_inputs) < 5:
                        bad_inputs.append(lits)
                    # No i-line is accepted on trust; unrecognized inputs must
                    # independently replay as derived clauses.
                    out.write(" ".join(parts[1:]) + "\n")
                continue
            kinds["deletion" if prefix == "d" else "addition"] += 1
            if parts[-1] != "0" or not line.endswith("\n"):
                kinds["truncated_line"] += 1
                continue
            out.write(line)
            if parts == ["0"]:
                last_empty = True
    report = dict(z3_version=call("get_full_version", S, []).decode(), seconds=elapsed,
                  status=status, reason=reason, timeout_seconds=seconds, counts=dict(kinds),
                  trace_size_limit_bytes=limit, reached_size_limit=(trace_capped or trace.stat().st_size == limit),
                  example_unmatched_inputs=bad_inputs, original_positive_unit=unit,
                  cnf_sha256=hashlib.sha256(cnf.read_bytes()).hexdigest(),
                  variables=nvars, clauses=len(clauses), derived_empty=last_empty,
                  normalization="Only exact original input clauses omitted; all other i-lines require proof.",
                  kernel_verdict=None, independent_replay=None)
    for path in ([trace, normalized_path] if save_normalized else [trace]):
        with path.open("rb") as fh:
            digest = hashlib.file_digest(fh, "sha256").hexdigest()
        report[path.name] = {"bytes": path.stat().st_size, "sha256": digest}
    (folder / "result.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("cnf", type=Path)
    parser.add_argument("out", type=Path)
    parser.add_argument("--seconds", type=int, default=120)
    parser.add_argument("--compress", action="store_true")
    args = parser.parse_args()
    run(args.cnf, args.out, args.seconds, args.compress)
