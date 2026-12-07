"""Rebuild all listed sources from scratch with stock Lean and audit the four exported modules."""
from pathlib import Path
import argparse
import hashlib
import json
import os
import re
import subprocess

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('lean', type=Path)
parser.add_argument('output', type=Path)
args = parser.parse_args()
lean = args.lean.resolve()
root = Path(__file__).resolve().parent
out = args.output.resolve()
out.mkdir(parents=True, exist_ok=True)
env = dict(os.environ, LEAN_PATH=str(out))
compiler = subprocess.check_output([str(lean), '--version'], text=True).strip()
if '4.33.1' not in compiler or '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' not in compiler:
    raise ValueError(compiler)
manifest = json.loads((root/'manifest.json').read_bytes())
receipts = []
allowed = {'propext','Classical.choice','Quot.sound'}

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

for entry in manifest:
    name = entry['module']
    src = out / (name + '.lean')
    obj = out / (name + '.olean')
    src.write_bytes((root / src.name).read_bytes())
    if digest(src) != entry['sha256']:
        raise ValueError(name + ': source mismatch')
    audited = entry.get('exports', [])
    command = [str(lean), '-j1', '--json']
    if audited:
        command.append('-DwarningAsError=true')
    command.extend(['-o', obj.name, src.name])
    result = subprocess.run(command, cwd=out, env=env, capture_output=True, text=True)
    (out / (name + '.jsonl')).write_text(result.stdout, encoding='utf-8')
    record = dict(module=name, source=entry['sha256'], command=command, compiler=compiler,
                  commit=os.environ.get('GITHUB_SHA'), exit_status=result.returncode, stderr=result.stderr)
    receipts.append(record)
    (out/'receipt.json').write_text(json.dumps(receipts, indent=2), encoding='utf-8')
    if result.returncode or result.stderr:
        raise RuntimeError(name + ': ' + result.stdout[:3000] + result.stderr)
    actual = {}
    for line in result.stdout.splitlines():
        message = json.loads(line)
        if not audited:
            continue
        if message['severity'] != 'information':
            raise ValueError(message)
        match = re.fullmatch(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
                             message['data'].strip())
        if not match or match[1] in actual:
            raise ValueError(message)
        actual[match[1]] = sorted(x.strip() for x in (match[2] or '').split(',') if x.strip())
        if set(actual[match[1]]) - allowed:
            raise ValueError(actual)
    if set(audited) != set(actual):
        raise ValueError((name, audited, actual))
    record['object_sha256'] = digest(obj)
    record['axioms'] = actual
    (out/'receipt.json').write_text(json.dumps(receipts, indent=2), encoding='utf-8')
    print(name, 'accepted', flush=True)
