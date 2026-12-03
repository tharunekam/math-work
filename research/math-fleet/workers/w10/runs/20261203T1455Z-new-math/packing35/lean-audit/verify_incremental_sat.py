"""Only tiny incremental-SAT controls; never loads a packing instance."""
from datetime import datetime, timezone
from hashlib import sha256
from importlib import metadata
from itertools import product
from pathlib import Path
import inspect
import json
import platform
import sys

TARGET = Path('/tmp/w10-180210011b6a-packing/python-sat')
sys.path.insert(0, str(TARGET))
import pysat
import pysolvers
from pysat.solvers import Solver
from incremental_sat import block_projection, model_satisfies, project_model


def test_solver(name):
    result = {'name': name}
    cnf = [[1, 2], [-1, 2]]
    with Solver(name=name, bootstrap_with=cnf, use_timer=True) as solver:
        result['wrapper_class'] = type(solver.solver).__name__
        result['wrapper_doc_prefix'] = (inspect.getdoc(type(solver.solver)) or '').splitlines()[:6]
        assert solver.solve() is True
        model = solver.get_model()
        assert model_satisfies(model, cnf)
        result['sat_model'] = model
        assert solver.solve(assumptions=[-2]) is False
        result['assumption_unsat_core'] = solver.get_core()
        assert solver.solve() is True
        assert model_satisfies(solver.get_model(), cnf)
        result['assumptions_are_temporary'] = True
        solver.add_clause([-2])
        assert solver.solve() is False
        result['added_clause_persists'] = True
    projected_cnf = [[-1, 2], [1, -2], [3, 4], [-3, -4]]
    expected = {
        tuple(i if values[i-1] else -i for i in [1, 2])
        for values in product([False, True], repeat=4)
        if all(any(values[abs(lit)-1] == (lit > 0) for lit in clause)
               for clause in projected_cnf)
    }
    with Solver(name=name, bootstrap_with=projected_cnf) as solver:
        profiles = []
        blocks = []
        while solver.solve():
            model = solver.get_model()
            assert model_satisfies(model, projected_cnf + blocks)
            profiles.append(project_model(model, [1, 2]))
            assert len(profiles) <= len(expected)
            blocks.append(block_projection(solver, model, [1, 2]))
        assert set(profiles) == expected
        assert len(profiles) == len(expected) == 2
        result['projection_profiles'] = profiles
        result['projection_blocks'] = blocks
        result['projection_exhausted'] = True
    with Solver(name=name, bootstrap_with=[[1, 2, 3]]) as solver:
        profiles = []
        blocks = []
        while solver.solve(assumptions=[2]):
            model = solver.get_model()
            assert model_satisfies(model, [[1, 2, 3]] + blocks, [2])
            profiles.append(project_model(model, [1]))
            assert len(profiles) <= 2
            blocks.append(block_projection(solver, model, [1], assumptions=[2, 2]))
        assert set(profiles) == {(1,), (-1,)}
        assert solver.solve(assumptions=[-2]) is True
        assert model_satisfies(solver.get_model(), [[1, 2, 3]] + blocks, [-2])
        result['guarded_blocks_preserve_other_assumption_case'] = True
        result['guarded_blocks'] = blocks
    with Solver(name=name, bootstrap_with=cnf) as solver:
        solver.conf_budget(100)
        result['limited_sat_status'] = solver.solve_limited()
        assert result['limited_sat_status'] is True
        assert model_satisfies(solver.get_model(), cnf)
    result['passed'] = True
    return result


def main():
    receipt = {
        'checked_at_utc': datetime.now(timezone.utc).isoformat(),
        'scope': 'Tiny SAT/UNSAT, model, assumptions, incremental projection and guarded-blocking controls only; no research formula loaded',
        'python': sys.version,
        'platform': platform.platform(),
        'target': str(TARGET),
        'pysat_version': pysat.__version__,
        'pysat_module': pysat.__file__,
        'native_extension': pysolvers.__file__,
        'native_extension_sha256': sha256(Path(pysolvers.__file__).read_bytes()).hexdigest(),
        'distribution_versions': {d.metadata['Name']: d.version for d in metadata.distributions(path=[str(TARGET)])},
        'documentation': 'https://pysathq.github.io/docs/html/api/solvers.html',
        'solver_controls': [],
        'all_passed': False,
    }
    for name in ['cadical300', 'cadical195', 'glucose4', 'minisat22']:
        result = test_solver(name)
        receipt['solver_controls'].append(result)
        print(json.dumps(result), flush=True)
    for model, variables in [([1], [2]), ([1, -1], [1]), ([1], [1, 1])]:
        try:
            project_model(model, variables)
        except ValueError:
            pass
        else:
            raise AssertionError('Invalid projection input was accepted')
    receipt['invalid_projection_inputs_rejected'] = True
    receipt['all_passed'] = True
    path = Path(__file__).parent / 'verification/python-sat-controls.json'
    receipt['source_sha256'] = {
        name: sha256((Path(__file__).parent/name).read_bytes()).hexdigest()
        for name in ['incremental_sat.py', 'verify_incremental_sat.py']
    }
    path.write_text(json.dumps(receipt, indent=2)+'\n')
    print(json.dumps({'receipt':str(path),'sha256':sha256(path.read_bytes()).hexdigest(),'all_passed':True}), flush=True)


if __name__ == '__main__':
    main()
