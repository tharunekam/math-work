"""Kernel check the two deepest H2 refutations using independently pinned upstream modules."""
import hashlib
import json
import re
import subprocess
from pathlib import Path

base = Path.cwd()
packet = Path(__file__).resolve().parent
formal = base / 'formal'
results = base / 'results'
results.mkdir(exist_ok=True)
manifest = json.loads((packet / 'manifest.json').read_bytes())

def require(condition, message):
    if not condition:
        raise ValueError(message)

def git(checkout, *args):
    return subprocess.check_output(['git', '-C', str(checkout), *args]).decode().strip()

def compile_module(module):
    output = formal / '.lake/build/lib/lean' / module.with_suffix('.olean')
    output.parent.mkdir(parents=True, exist_ok=True)
    log = results / (module.stem + '.log')
    with log.open('w') as stream:
        result = subprocess.run(['lake', 'env', 'lean', '-o', str(output), str(module)],
                                cwd=formal, stdout=stream, stderr=subprocess.STDOUT)
    contents = log.read_text()
    if result.returncode != 0:
        print(contents[-12000:], flush=True)
        raise RuntimeError('Lean failed to compile ' + str(module))
    require(output.is_file(), 'missing ' + str(output))
    require('sorryAx' not in contents and "declaration uses 'sorry'" not in contents, str(module))
    print('Checked', module, flush=True)
    return contents

for name, revision in manifest['revisions'].items():
    require(git(base / name, 'rev-parse', 'HEAD') == revision, 'wrong pin for ' + name)
require(git(formal / '.lake/packages/mathlib', 'rev-parse', 'HEAD') == manifest['mathlib'], 'wrong Mathlib')
records = []
for source in manifest['sources']:
    repo = base / source['checkout']
    data = (repo / source['path']).read_bytes()
    raw = hashlib.sha256(data).hexdigest()
    require(git(repo, 'hash-object', source['path']) == source['blob'], source['path'] + ' blob mismatch')
    require(git(repo, 'rev-parse', 'HEAD:' + source['path']) == source['blob'], 'wrong checked-in blob')
    require(source.get('sha256', raw) == raw, source['path'] + ' SHA256 mismatch')
    if 'declaration_name' in source:
        before = b'theorem OMA.solution :'
        after = ('theorem ' + source['declaration_name'] + ' :').encode()
        require(data.count(before) == 1 and data.count(b'OMA.solution') == 1, 'ambiguous rename')
        data = data.replace(before, after)
    module = Path(*source['module'].split('.')).with_suffix('.lean')
    target = formal / module
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_bytes(data)
    records.append({'path': source['path'], 'blob': source['blob'], 'original_sha256': raw,
                    'compiled_sha256': hashlib.sha256(data).hexdigest()})
    compile_module(module)
companion = (packet / 'DeepChain.lean').read_bytes()
(formal / 'W106DeepChain.lean').write_bytes(companion)
log = compile_module(Path('W106DeepChain.lean'))
observed = {n: sorted(x.strip() for x in names.split(','))
            for n, names in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", log)}
require(observed == {n: manifest['axioms'] for n in manifest['declarations']}, 'wrong axioms: ' + repr(observed))
receipt = {'status': 'kernel-checked', 'axioms': observed, 'revisions': manifest['revisions'],
           'evidence_commit': git(base / 'evidence', 'rev-parse', 'HEAD'), 'input_digests': records,
           'companion_sha256': hashlib.sha256(companion).hexdigest()}
(results / 'receipt.json').write_text(json.dumps(receipt, indent=2) + '\n')
print(json.dumps(receipt, indent=2))
