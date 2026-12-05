"""Exercise the actual checker's scope routing with synthetic compiler logs."""
import argparse
import datetime
import json
import re
import sys
from pathlib import Path
from tempfile import TemporaryDirectory


def check(runner, root, guard, fault=None):
    text = runner.read_text()
    body = text[text.index('modules = ['):]
    declared = set(re.findall(r'^#print axioms (.+)$', (root/'ci'/(guard+'.lean')).read_text(), re.M))
    assert declared
    with TemporaryDirectory() as temp:
        results = Path(temp)
        receipt = {'audited_guard': guard, 'steps': []}

        def simulate(source, package_root, module):
            names = re.findall(r'^#print axioms (.+)$', source.read_text(), re.M)
            output = ''.join(f"'{n}' does not depend on any axioms\n" for n in names)
            if module == guard and fault == 'bad-output':
                output += "warning: unexpected\n"
            code = int(module == guard and fault == 'guard-compile')
            receipt['steps'].append({'source': str(source), 'exit_code': code})
            (results/(module+'.log')).write_text(output)
            return code == 0

        ctx = dict(root=root, results=results, receipt=receipt, Path=Path, compile_source=simulate,
                   save=lambda: None, args=argparse.Namespace(guard=guard),
                   re=re, sys=sys, datetime=datetime)
        try:
            exec(compile(body, runner.name, 'exec'), ctx)
        except SystemExit as result:
            assert result.code == int(fault is not None), (guard, fault, result.code)
        assert receipt['kernel_commands_and_axiom_audit_succeeded'] == (fault is None)
        if fault is None:
            assert set(receipt['axiom_free']) == declared
            assert not receipt['extra_output'] and not receipt['unexpected_axioms']
        return len(declared), len(receipt['steps'])


if __name__ == '__main__':
    runner, root = map(Path, sys.argv[1:])
    records = []
    for guard in ['ResearchGuard', 'VerifiedDyadicGuard', 'VerifiedRulerGuard', 'VerifiedSpacingGuard']:
        for fault in (None, 'bad-output', 'guard-compile'):
            count, steps = check(runner, root, guard, fault)
            records.append({'guard': guard, 'injected_fault': fault, 'declarations': count, 'steps': steps})
    print(json.dumps({'scope': 'synthetic routing and failure regression; no Lean verdict', 'cases': records}, indent=2))
