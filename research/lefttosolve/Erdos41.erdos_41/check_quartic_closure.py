"""Check the finite B3 quartic and scalar modules under the exact upstream Lean kernel."""
from collections import OrderedDict
from hashlib import sha256
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import time

from depth16_global_optimize import push_file
from depth15_hosted import PROBLEM, RECEIPTS

TARGETS = ('EndpointTripleMomentNumerics', 'PairKernelSeries', 'UnitCubicSeparation',
           'FiniteUnitCubicHorizon', 'QuarterCubicPrice', 'RmsCubicPrice',
           'FifteenFourteenthsPrice', 'AdditiveGrid2048', 'AdditiveGrid1000')
IMPORT = re.compile(r'^\s*(?:(?:public|meta)\s+)*import\s+([A-Za-z0-9_.]+)', re.M)
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}


def dependencies(targets=TARGETS):
    """Resolve only core and the research branch's own explicit sources."""
    result = OrderedDict()
    visiting = set()

    def add(module):
        if module in result:
            return
        if module in visiting:
            raise RuntimeError(f'cyclic local import through {module}')
        visiting.add(module)
        candidates = [folder / (module + '.lean') for folder in (PROBLEM, PROBLEM / 'finite-packing', PROBLEM / 'extremal-kernel', PROBLEM / 'power-kernel', PROBLEM / 'rank12-closed-280')]
        source = next((p for p in candidates if p.is_file()), None)
        if source is None:
            raise FileNotFoundError(f'missing local module {module}')
        names = [name for name in IMPORT.findall(source.read_text())
                 if name.split('.')[0] not in {'Init', 'Lean', 'Std'}]
        for name in names:
            add(name)
        visiting.remove(module)
        result[module] = (source, names)

    for module in targets:
        add(module)
    return result


def main(targets=TARGETS, receipt_prefix='primitive-quartic-hosted', title='finite quartic'):
    revision = subprocess.check_output(['git', 'rev-parse', 'HEAD'], text=True).strip()
    version = subprocess.check_output(['lean', '--version'], text=True).strip()
    if '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' not in version:
        raise RuntimeError(f'unexpected Lean kernel: {version}')
    modules = dependencies(targets)
    run_id = os.environ['GITHUB_RUN_ID']
    receipt = {'source_commit': revision, 'lean_version': version,
               'workflow': f'https://github.com/{os.environ["GITHUB_REPOSITORY"]}/actions/runs/{run_id}',
               'targets': list(targets), 'lean_path': '.', 'modules': []}
    passed = set()
    with tempfile.TemporaryDirectory(prefix='w48-quartic-kernel-') as tmp:
        build = Path(tmp)
        for module, (source, requires) in modules.items():
            data = source.read_bytes()
            out = {'module': module, 'source_path': str(source),
                   'source_sha256': sha256(data).hexdigest(), 'requires': requires}
            receipt['modules'].append(out)
            blocked = [u for u in requires if u not in passed]
            if blocked:
                out['blocked_imports'] = blocked
                continue
            shutil.copyfile(source, build / (module + '.lean'))
            command = ['lean', '-j1', '-DElab.async=false', '-o', module + '.olean', module + '.lean']
            start = time.monotonic()
            try:
                done = subprocess.run(command, cwd=build, env=dict(os.environ, LEAN_PATH='.'),
                                      text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                      timeout=480)
                log, status = done.stdout, done.returncode
            except subprocess.TimeoutExpired as exc:
                raw = exc.stdout or ''
                log = raw.decode(errors='replace') if isinstance(raw, bytes) else raw
                log += '\nStopped after the eight-minute module limit.\n'
                status = 124
            print(f'{module}: exit {status}\n{log}', flush=True)
            axiom_lists = re.findall(r'depends on axioms:\s*\[([^\]]*)\]', log)
            names = {a.strip() for group in axiom_lists for a in group.split(',') if a.strip()}
            obj = build / (module + '.olean')
            good = (status == 0 and obj.is_file() and obj.stat().st_size > 0 and 'axioms' in log
                    and names <= ALLOWED and not re.search(r'warning:|error:|sorryAx', log))
            out.update(command=command, exit_status=status, stdout=log, axioms=sorted(names),
                       olean_bytes=obj.stat().st_size if obj.is_file() else 0,
                       seconds=round(time.monotonic()-start, 3), validated=good)
            if good:
                passed.add(module)
    receipt['all_passed'] = len(passed) == len(modules)
    path = RECEIPTS / f'{receipt_prefix}-{revision[:12]}.json'
    push_file(path, receipt, f'Erdos41: record {title} kernel audits at {revision[:12]} [root sorry: 1]')
    if not receipt['all_passed']:
        raise SystemExit(1)


if __name__ == '__main__':
    main()
