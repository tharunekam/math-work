"""Rebuild the pure even-factor cuts and missing-order arithmetic with pinned Lean."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile


MODULES = ('AllOrders', 'OrderBands', 'MissingTail', 'EvenPorts', 'ComponentBoundary',
           'OddBoundary', 'RegularCutTotal', 'BoundaryTotals', 'RegularDescent')


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--lean', required=True)
    parser.add_argument('--factor-build', type=Path, required=True)
    parser.add_argument('--order-sources', type=Path, required=True)
    parser.add_argument('--receipt', type=Path, required=True)
    args = parser.parse_args()
    lean = Path(shutil.which(args.lean) or args.lean).resolve(strict=True)
    factor = args.factor_build.resolve(strict=True)
    root = Path(__file__).resolve().parent
    version = subprocess.check_output([lean, '--version'], text=True).strip()
    if 'version 4.33.1,' not in version:
        raise ValueError(version)
    results = []
    with tempfile.TemporaryDirectory(dir=root) as temporary:
        build = Path(temporary)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, (build, factor))))
        for module in MODULES:
            source = (args.order_sources if module in ('AllOrders', 'OrderBands') else root) / (module + '.lean')
            artifact = build / (module + '.olean')
            checks = ['-j1', '-o', str(artifact), str(source)]
            run = subprocess.run([lean, *checks], stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, env=env)
            if run.returncode or not artifact.is_file() or not artifact.stat().st_size or any(t in run.stdout for t in ('error:', 'sorryAx', 'warning:')):
                raise RuntimeError(module + '\n' + run.stdout)
            results.append(dict(module=module, sha256=hashlib.sha256(source.read_bytes()).hexdigest(),
                                exit_code=run.returncode, stdout=run.stdout))
        audit_names = ('regularCutTotal', 'paritySumLeBoundary', 'oddComponentBounds', 'regularCutOfComponents')
        audit = build / 'LegacyCutAudit.lean'
        audit.write_text('import RegularCutTotal\n' + ''.join('#print axioms Ramsey552.RegularCutTotal.' + name + '\n' for name in audit_names))
        printed = subprocess.check_output([lean, '-j1', audit], env=env, text=True)
        if any(t in printed for t in ('sorryAx', 'error:', 'warning:')) or any(name not in printed for name in audit_names):
            raise ValueError(printed)
    payload = dict(lean=version, command='lean -j1 -o BUILD/MODULE.olean SOURCE/MODULE.lean',
                   finite_dependency='factor/full-factor-kernel-receipt.json', modules=results,
                   additional_axiom_checks=printed.splitlines(), mathlib_factor_extraction='pending hosted integration',
                   original_problem_solved=False)
    args.receipt.write_text(json.dumps(payload, indent=2) + '\n')
    print(len(results), 'modules passed with no diagnostics beyond axiom reports')


if __name__ == '__main__':
    main()
