"""Rebuild a specified certificate from its transitive local Lean imports.

For a previously archived build, --receipts checks those exact source
hashes, standard-axiom reports and compiler outputs without rebuilding.
"""
from argparse import ArgumentParser
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import shutil
from tempfile import TemporaryDirectory

PIN = '819816b2e0a3bf405af45ae5c7af2491d8f5bee6'
RELEASE = '890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235'
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
parser = ArgumentParser(description=__doc__)
parser.add_argument('target', nargs='+', help='unqualified local Lean module')
parser.add_argument('--sources', type=Path, default=Path(__file__).resolve().parent)
parser.add_argument('--receipts', type=Path, help='validate original compiler receipts')
parser.add_argument('--lean', default='lean', help='pinned compiler used for a fresh build')
parser.add_argument('--out', type=Path, help='save JSON instead of printing to stdout')
args = parser.parse_args()
sources = {}
for path in args.sources.rglob('Rule30Gap16*.lean'):
    if path.stem in sources:
        raise ValueError(f'duplicate module {path.stem}')
    sources[path.stem] = path
ordered = []
visiting = set()
def visit(name):
    if name in ordered:
        return
    if name in visiting:
        raise ValueError(f'import cycle at {name}')
    visiting.add(name)
    text = sources[name].read_text()
    imports = [token for row in text.splitlines() if row.startswith('import ') for token in row.split()[1:]]
    for dep in imports:
        if dep in sources:
            visit(dep)
        elif dep != 'Init':
            raise ValueError(f'{name} needs external module {dep}')
    visiting.remove(name)
    ordered.append(name)
for target in args.target:
    visit(target)

def validate(name, record):
    source = sha256(sources[name].read_bytes()).hexdigest()
    if (record['source_sha256'] != source or record['module'] != name or record['exit'] != 0
            or not re.fullmatch('[a-f0-9]{64}', record['olean_sha256']) or record['olean_bytes'] < 1):
        raise ValueError(f'source or output mismatch at {name}')
    reports = {}
    for line in record['stdout'].splitlines():
        match = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]+)\]", line)
        pure = re.fullmatch(r"'([^']+)' does not depend on any axioms", line)
        if match:
            axioms = set(match[2].split(', '))
            if axioms - ALLOWED:
                raise ValueError(f'unapproved axioms in {name}: {axioms - ALLOWED}')
            reports[match[1]] = sorted(axioms)
        elif pure:
            reports[pure[1]] = []
        elif line:
            raise ValueError(f'unexpected compiler output in {name}: {line}')
    return {**record, 'source':str(sources[name].relative_to(args.sources)), 'reports':reports}

results = {}
if args.receipts:
    index = {}
    for path in args.receipts.glob('*'):
        if not path.name.endswith(('.receipt', '.receipt.json')):
            continue
        rec = json.loads(path.read_bytes())
        if rec.get('module') in ordered and rec.get('exit') == 0 and rec.get('official_release_sha256') == RELEASE:
            index[(rec['module'], rec['source_sha256'])] = rec
    for name in ordered:
        key = (name, sha256(sources[name].read_bytes()).hexdigest())
        results[name] = validate(name, index[key])
    mode = 'source-matched original kernel receipts'
else:
    executable = shutil.which(args.lean)
    if executable is None:
        raise FileNotFoundError(args.lean)
    executable = str(Path(executable).resolve())
    version = subprocess.check_output([executable, '--version'],text=True)
    if '4.33.1' not in version or PIN not in version:
        raise ValueError(version)
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        env = {**os.environ, 'LEAN_PATH': str(work)}
        for name in ordered:
            data = sources[name].read_bytes()
            (work/(name+'.lean')).write_bytes(data)
            cmd = [executable, '-j1', '-o',name+'.olean',name+'.lean']
            result = subprocess.run(cmd, cwd=work, env=env, capture_output=True, text=True)
            if result.returncode or result.stderr:
                raise RuntimeError(f'{name}: {result.stdout}{result.stderr}')
            compiled = (work/(name+'.olean')).read_bytes()
            results[name] = validate(name, {'module':name,'source_sha256':sha256(data).hexdigest(),
                'command':cmd,'exit':result.returncode,'stdout':result.stdout,'olean_bytes':len(compiled),
                'olean_sha256':sha256(compiled).hexdigest(),'lean_version':version.strip()})
    mode = 'fresh compilation'
report = {'targets':args.target,'mode':mode,'lean_commit':PIN,'modules':results,'root_proved':False}
encoded = json.dumps(report,indent=2) + '\n'
if args.out:
    args.out.write_text(encoded)
else:
    print(encoded,end='')
