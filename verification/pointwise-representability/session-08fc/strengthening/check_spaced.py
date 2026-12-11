#!/usr/bin/env python3
"""Reproduce the exact Init-only source, contract, axiom audit and fresh kernel check."""
import argparse
import datetime
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import time

parser = argparse.ArgumentParser()
parser.add_argument('--repo', type=Path, required=True)
parser.add_argument('--lean-root', type=Path, required=True)
parser.add_argument('--results', type=Path, required=True)
args = parser.parse_args()
repo, runtime, out = (p.resolve() for p in (args.repo, args.lean_root, args.results))
project = out / 'project'
(project / 'lemmas').mkdir(parents=True, exist_ok=True)
packet = repo / 'verification/pointwise-representability/session-08fc/strengthening'
inputs = {
    'lemmas/SunSpacedProduct08fc.lean': repo / 'lemmas/SunSpacedProduct08fc.lean',
    'SunSpacedProduct08fcContract.lean': packet / 'spaced-contract.lean',
}
digest = lambda raw: hashlib.sha256(raw).hexdigest()
receipt = {
    'session': 'sess-20261211-2258-08fc',
    'state': 'pending',
    'started_at': datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'registered_problem_solved': False,
    'official_checker_run': False,
    'scope': 'Six arithmetic progression-product theorems and six independent contracts only.',
    'inputs': {}, 'commands': [],
}
for dest, source in inputs.items():
    raw = source.read_bytes()
    receipt['inputs'][dest] = {
        'bytes': len(raw), 'sha256': digest(raw),
        'git_blob': hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest(),
    }
    (project / dest).write_bytes(raw)
names = ['progression_pos', 'progression_mono_count', 'progression_le_prod',
         'gap_four', 'inert_progression_le_prod', 'multiplier_lower_bound']
fullnames = [ns + '.' + name for ns in ('SunSpacedProduct08fc', 'SunSpacedProduct08fcContract')
             for name in names]
audit = 'import SunSpacedProduct08fcContract\n\n/-! # Exact named type and axiom audit -/\n\n'
audit += '\n'.join('#check @' + n + '\n#print axioms ' + n for n in fullnames) + '\n'
(project / 'Audit.lean').write_text(audit)
env = dict(os.environ)
env['LEAN_PATH'] = str(project)
env['PATH'] = str(runtime / 'bin') + os.pathsep + env.get('PATH', '')
lean = runtime / 'bin/lean'
checker = runtime / 'bin/leanchecker'
flags = ['-j1', '-DwarningAsError=true', '-DautoImplicit=false', '-DrelaxedAutoImplicit=false',
         '-DElab.async=false', '-DmaxHeartbeats=4000000', '-DmaxRecDepth=4096', '--json']

def run(label, command):
    started = time.monotonic()
    process = subprocess.run([str(a) for a in command], cwd=project, env=env,
                             stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=300)
    entry = {'label': label, 'command': [str(a) for a in command],
             'cwd': str(project), 'exit_code': process.returncode,
             'elapsed_seconds': time.monotonic() - started}
    for channel in ['stdout', 'stderr']:
        raw = getattr(process, channel)
        path = label + '.' + channel
        (out / path).write_bytes(raw)
        entry[channel] = path
        entry[channel + '_sha256'] = digest(raw)
    receipt['commands'].append(entry)
    if process.returncode:
        raise RuntimeError(label + ' failed: ' + process.stdout.decode() + process.stderr.decode())
    return process.stdout

try:
    version = run('version', [lean, '--version']).decode().strip()
    assert '4.33.1' in version and '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in version
    receipt['lean_version'] = version
    receipt['binaries'] = {p.name: digest(p.read_bytes()) for p in [lean, checker]}
    receipt['release_sha256'] = '890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235'
    for name in ['lemmas/SunSpacedProduct08fc', 'SunSpacedProduct08fcContract']:
        raw = run('compile-' + name.replace('/', '-'), [lean, *flags, '-o', name + '.olean', name + '.lean'])
        assert raw == b'', 'Compiler produced unexpected diagnostics'
    raw = run('audit', [lean, *flags, 'Audit.lean'])
    messages = [json.loads(line) for line in raw.decode().splitlines() if line.strip()]
    assert len(messages) == 2 * len(fullnames)
    assert all(m.get('severity') == 'information' for m in messages)
    receipt['named_axioms'] = {}
    for name, type_message, axiom_message in zip(fullnames, messages[::2], messages[1::2]):
        report = axiom_message['data']
        assert name in report
        match = re.search(r'depends on axioms: \[(.*?)\]', report, re.S)
        if match:
            axioms = [a.strip() for a in match.group(1).split(',') if a.strip()]
        else:
            assert 'does not depend on any axioms' in report
            axioms = []
        assert set(axioms) <= {'propext', 'Classical.choice', 'Quot.sound'}
        receipt['named_axioms'][name] = {'axioms': axioms, 'report': report, 'type': type_message['data']}
    run('fresh-kernel', [checker, '--fresh', '--verbose', 'SunSpacedProduct08fcContract'])
    receipt['compiled_objects'] = {p.relative_to(project).as_posix(): digest(p.read_bytes())
                                   for p in project.rglob('*.olean*') if p.is_file()}
    receipt['state'] = 'accepted'
except Exception as error:
    receipt['state'] = 'rejected'
    receipt['error'] = str(error)
finally:
    receipt['finished_at'] = datetime.datetime.now(datetime.timezone.utc).isoformat()
    (out / 'receipt.json').write_text(json.dumps(receipt, indent=2) + '\n')
print(json.dumps({k: receipt.get(k) for k in ['state', 'scope', 'error', 'lean_version']}))
raise SystemExit(0 if receipt['state'] == 'accepted' else 1)
