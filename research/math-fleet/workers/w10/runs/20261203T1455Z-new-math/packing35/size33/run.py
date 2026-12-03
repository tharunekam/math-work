"""One bounded PySAT CaDiCaL300 run of the unrestricted size-33 instance."""
from datetime import datetime, timezone
from pathlib import Path
import argparse
import ast
import hashlib
import json
import os
import signal
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parent
TMP = Path('/tmp/w10-180210011b6a-packing/size33')
PYSAT = Path('/tmp/w10-180210011b6a-packing/python-sat')


def sha(path):
    digest = hashlib.sha256()
    with path.open('rb') as stream:
        for block in iter(lambda: stream.read(1 << 20), b''):
            digest.update(block)
    return digest.hexdigest()


def write_json(path, data):
    temporary = path.with_suffix(path.suffix+'.new')
    temporary.write_text(json.dumps(data, indent=2)+'\n')
    temporary.replace(path)


def worker():
    sys.path.insert(0, str(PYSAT))
    import pysat
    import pysolvers
    from pysat.solvers import Solver
    from model import N, TARGET_TILES, MAX_HOLES, build
    from verify_witness import check_model
    TMP.mkdir(parents=True, exist_ok=True)
    original = ROOT.parent/'totalizer_model.py'
    def class_ast(path):
        return ast.dump(next(node for node in ast.parse(path.read_text()).body
                             if isinstance(node, ast.ClassDef) and node.name == 'Totalizer'))
    assert class_ast(original) == class_ast(ROOT/'model.py')
    data = build()
    cnf = TMP/'unrestricted33-le14.cnf'
    with cnf.open('w') as stream:
        stream.write(f"p cnf {data['variables']} {len(data['clauses'])}\n")
        for clause in data['clauses']:
            stream.write(' '.join(map(str, clause))+' 0\n')
    meta = {
        'generated_at_utc': datetime.now(timezone.utc).isoformat(),
        'n': N, 'target_tiles': TARGET_TILES, 'hole_upper_bound': MAX_HOLES,
        'placements': len(data['tiles']), 'board_cells': len(data['holes']),
        'variables': data['variables'], 'clauses': len(data['clauses']),
        'physical_clause_count': data['physical_clause_count'],
        'counter_node_count': data['counter_node_count'],
        'counter_type': 'balanced exact unary totalizer, truncated at threshold 15',
        'counter_source_sha256': sha(original),
        'counter_class_ast_matches_source': True,
        'additional_geometric_assumptions': [],
        'cnf': str(cnf), 'cnf_sha256': sha(cnf), 'cnf_bytes': cnf.stat().st_size,
        'source_sha256': {name: sha(ROOT/name) for name in ['model.py','run.py','verify_witness.py']},
        'pysat_version': pysat.__version__, 'solver': 'cadical300',
        'solver_wrapper_documented_version': 'CaDiCaL 3.0.0',
        'native_extension': pysolvers.__file__,
        'native_extension_sha256': sha(Path(pysolvers.__file__)),
        'proof_trace_requested': False,
        'unsat_status_requires_independent_certificate': True,
    }
    write_json(ROOT/'input.json', meta)
    print(json.dumps(meta), flush=True)
    started = time.monotonic()
    with Solver(name='cadical300', bootstrap_with=data['clauses'], use_timer=True) as solver:
        solver.configure({'seed': 0})
        status = None
        calls = 0
        while status is None:
            solver.conf_budget(10000)
            status = solver.solve_limited()
            calls += 1
            progress = {'status': 'UNKNOWN' if status is None else ('SAT' if status else 'UNSAT'),
                        'solve_elapsed_seconds': time.monotonic()-started,
                        'limited_calls': calls, 'accum_stats': solver.accum_stats(),
                        'solver_cpu_seconds': solver.time_accum(),
                        'cnf_sha256': meta['cnf_sha256']}
            write_json(ROOT/'progress.json', progress)
            print(json.dumps(progress), flush=True)
        result = dict(progress)
        result['finished_at_utc'] = datetime.now(timezone.utc).isoformat()
        result['proof_certificate_available'] = False
        if status:
            model = solver.get_model()
            write_json(TMP/'sat-model.json', model)
            verified = check_model(model, data)
            write_json(ROOT/'verified-packing.json', verified)
            result['geometric_verification'] = verified['solver_model_geometry']
            result['normalized_geometry'] = verified['normalized_geometry']
            result['model_sha256'] = sha(TMP/'sat-model.json')
            result['verified_packing_sha256'] = sha(ROOT/'verified-packing.json')
        write_json(ROOT/'worker-result.json', result)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--worker', action='store_true')
    parser.add_argument('--seconds', type=int, default=300)
    args = parser.parse_args()
    if args.worker:
        worker()
        return
    if args.seconds <= 0:
        raise ValueError('Time bound must be positive')
    if (ROOT/'result.json').exists():
        raise RuntimeError('A result already exists; preserve it before starting a deliberate new run')
    TMP.mkdir(parents=True, exist_ok=True)
    command = [sys.executable, '-B', str(Path(__file__).resolve()), '--worker']
    started = time.monotonic()
    begun = datetime.now(timezone.utc).isoformat()
    timed_out = False
    with (ROOT/'solver.log').open('w') as log:
        process = subprocess.Popen(command, stdout=log, stderr=subprocess.STDOUT,
                                   start_new_session=True)
        try:
            code = process.wait(timeout=args.seconds)
        except subprocess.TimeoutExpired:
            timed_out = True
            os.killpg(process.pid, signal.SIGTERM)
            try:
                code = process.wait(timeout=5)
            except subprocess.TimeoutExpired:
                os.killpg(process.pid, signal.SIGKILL)
                code = process.wait()
    result = {'started_at_utc': begun, 'finished_at_utc': datetime.now(timezone.utc).isoformat(),
              'elapsed_seconds': time.monotonic()-started, 'wall_bound_seconds': args.seconds,
              'command': command, 'worker_exit_code': code, 'timed_out': timed_out,
              'status': 'UNKNOWN' if timed_out else 'ERROR',
              'proof_certificate_available': False}
    if (ROOT/'input.json').exists():
        result['cnf_sha256'] = json.loads((ROOT/'input.json').read_text())['cnf_sha256']
    if (ROOT/'progress.json').exists():
        result['last_progress'] = json.loads((ROOT/'progress.json').read_text())
    if not timed_out and code == 0 and (ROOT/'worker-result.json').exists():
        result.update(json.loads((ROOT/'worker-result.json').read_text()))
    write_json(ROOT/'result.json', result)
    print(json.dumps(result), flush=True)


if __name__ == '__main__':
    main()
