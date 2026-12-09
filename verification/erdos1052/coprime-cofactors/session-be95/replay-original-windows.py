"""Compile the cross-seed module against the catalogue's merged reduction and audit its public theorems."""
import hashlib
import json
import os
import re
import shlex
import shutil
import subprocess
import sys
from pathlib import Path


root = Path.cwd().resolve()
formal = root / 'formal'
checker = root / 'checker'
evidence = root / 'evidence'
results = root / 'results'
stage = root / 'stage'
results.mkdir(exist_ok=True)
stage.mkdir(exist_ok=True)
source_dir = evidence / 'research/math-fleet/workers/w154/valuation53'
canonical_module = 'OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1'
target = sys.argv[1] if len(sys.argv) == 2 else 'Level18CrossSeed'
audits = {
    'Level18CrossSeed': ['Level18CrossSeed.meeting_paths', 'Level18CrossSeed.exclusions'],
    'CoprimeCofactorObstructions': ['Uniform53.exists_seed_progression', 'Level18Uniform.reciprocity_seed',
                                   'Uniform53.excludes_class', 'Uniform53.exists_coprime_obstruction',
                                   'Uniform53.arbitrary_progression_gaps'],
}
audits['BinaryCofactorObstructions'] = [
    'BinaryCofactor53.forbidden_binary_divisor', 'BinaryCofactor53.fresh_binary_divisor',
    'BinaryCofactor53.explicit_binary_divisors', 'BinaryCofactor53.arbitrary_binary_gaps',
]
assert target in audits
owned = ['CoprimeCofactorObstructions', target] if target == 'BinaryCofactorObstructions' else [target]
modules = ['Repeated53Levels', 'UnitaryOrdinaryPaths', 'Unitary53OddPaths', *owned]
receipt = {'commands': [], 'sources': {}}


def save():
    (results / 'receipt.json').write_text(json.dumps(receipt, indent=2) + '\n')


def run(label, args, cwd, env=None):
    print(f'[{label}] {shlex.join(args)}', flush=True)
    cp = subprocess.run(args, cwd=cwd, env=env, capture_output=True, text=True)
    (results / f'{label}.stdout').write_text(cp.stdout)
    (results / f'{label}.stderr').write_text(cp.stderr)
    receipt['commands'].append({'command': args, 'cwd': str(cwd), 'exit_code': cp.returncode,
                                'stdout': f'{label}.stdout', 'stderr': f'{label}.stderr'})
    save()
    if cp.returncode:
        print(cp.stdout[-10000:], cp.stderr[-10000:], flush=True)
        cp.check_returncode()
    return cp.stdout.strip()


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


for label, path in [('evidence', evidence), ('canonical', checker), ('formal', formal),
                    ('mathlib', formal / '.lake/packages/mathlib')]:
    receipt[label + '_commit'] = run('git-' + label, ['git', 'rev-parse', 'HEAD'], path)
receipt['lean_version'] = run('lean-version', ['lean', '--version'], formal)
assert '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in receipt['lean_version']
assert receipt['evidence_commit'] == os.environ['GITHUB_SHA']
for label in ('canonical', 'formal', 'mathlib'):
    assert receipt[label + '_commit'] == os.environ[label.upper()]

# Match the historical merged-library options in tools/check.sh.
with (formal / 'lakefile.toml').open('a') as lakefile:
    for library in ['OMAStatements', 'OMAReductions']:
        (formal / library).mkdir(exist_ok=True)
        lakefile.write(f'\n[[lean_lib]]\nname = "{library}"\nglobs = ["{library}.+"]\n'
                       'leanOptions = { autoImplicit = true, relaxedAutoImplicit = true }\n')
run('stage-canonical', ['lean', '--run', str(checker / 'tools/oma_stage.lean'), str(checker),
                         canonical_module, '--git'], formal)
run('build-canonical', ['lake', 'build', canonical_module], formal)
search_path = run('lean-path', ['lake', 'env', sys.executable, '-I', '-c', 'import os; print(os.environ["LEAN_PATH"])'], formal)
paths = [str((formal / p).resolve()) for p in search_path.split(os.pathsep) if p]
env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(stage), *paths]))
receipt['LEAN_PATH'] = env['LEAN_PATH']
for name in modules:
    path = (evidence / 'lemmas' if name in owned else source_dir) / (name + '.lean')
    shutil.copyfile(path, stage / path.name)
    receipt['sources'][str(path.relative_to(evidence))] = sha(path)
    (results / path.name).write_bytes(path.read_bytes())
    args = ['lean', '-j1']
    if name in owned:
        args.append('-DwarningAsError=true')
    run('compile-' + name, [*args, '-o', name + '.olean', path.name], stage, env)
run('kernel-replay', ['leanchecker', target], stage, env)

source = '\n'.join((stage / (module + '.lean')).read_text() for module in owned)
public_names = re.findall(r'^(?:theorem|lemma) ([A-Za-z0-9_]+)', source, re.M)
expected = {name for module in owned for name in audits[module]}
assert sorted(public_names) == sorted(n.split('.')[-1] for n in expected)
audit = (f'import {target}\n\n/-! Axiom audit for the level-18 exclusion theorems. -/\n\n'
         + ''.join(f'#print axioms {name}\n' for name in sorted(expected)))
(stage / 'Audit.lean').write_text(audit)
(results / 'Audit.lean').write_text(audit)
log = run('axioms', ['lean', '-j1', '-DwarningAsError=true', 'Audit.lean'], stage, env)
audit_rows = {}
for line in log.splitlines():
    match = re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])", line)
    assert match, line
    axioms = match[2].split(', ') if match[2] else []
    assert set(axioms) <= {'propext', 'Classical.choice', 'Quot.sound'}, line
    audit_rows[match[1]] = axioms
assert set(audit_rows) == expected, (audit_rows, expected)
receipt['axioms'] = audit_rows
receipt['status'] = 'passed'
save()
print(json.dumps({'status': 'passed', 'public_theorems': sorted(expected),
                  'sha256': receipt['sources']['lemmas/' + target + '.lean']}))
