"""Publish the full finite witness kernel receipt after a successful verification stage."""
import os
from pathlib import Path
import re
import sys

from depth15_hosted import RECEIPTS, push_file

part = sys.argv[1]
if part not in ('core', 'upstream'):
    raise ValueError('unexpected checker stage')
parts = ('core',) if part == 'core' else ('core', 'upstream')
required = {'core': ('row_b3', 'increasing', 'cubic_deadlines'),
            'upstream': ('upstream_row_condition',)}
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
logs = {}
for name in parts:
    log = (Path(os.environ['RUNNER_TEMP']) / f'depth15-witness-{name}.txt').read_text()
    if 'sorryAx' in log or 'error:' in log or 'declaration uses' in log:
        raise ValueError('unapproved dependency in checker output')
    for group in re.findall(r'depends on axioms:\s*\[([^\]]*)\]', log):
        if set(map(str.strip, group.split(','))) - allowed:
            raise ValueError('unapproved kernel axiom')
    for theorem in required[name]:
        if 'Erdos41.DepthFifteen.' + theorem not in log:
            raise ValueError('missing theorem audit for ' + theorem)
    logs[name] = log
result = {'scope': 'finite 15-point B3 witness and cubic upper bound', 'checked_stage': part,
          'source_commit': os.environ['GITHUB_SHA'],
          'formal_conjectures_commit': '9097e2f90e66d2f6244209cb1c07f7120d17ec53',
          'workflow': 'https://github.com/' + os.environ['GITHUB_REPOSITORY'] +
                      '/actions/runs/' + os.environ['GITHUB_RUN_ID'],
          'exit_status': 0, 'stdout_and_stderr': logs}
filename = 'depth15-witness-core-kernel.json' if part == 'core' else 'depth15-witness-kernel.json'
push_file(RECEIPTS / filename, result,
          f'Erdos41: kernel-check 15-point cubic witness, {part} stage (root 1 sorry)')
