"""Recheck upstream identities, load stock Windows Lean and restore every pinned dependency."""
from hashlib import sha1, sha256
import json
import os
from pathlib import Path
import runpy
import subprocess
import sys

root = Path.cwd()
program = Path(__file__).resolve().parent
contract = json.loads((program/'contract.json').read_bytes())
result = root/'result'
result.mkdir(exist_ok=True)
native_loader = Path('research/math-fleet/workers/w843/late-primes/admissible-components/review/windows/check.py')
worker = root/'worker/research/math-fleet/workers/w382/finset-package'

def git(directory, *args):
    return subprocess.check_output(['git', '-C', directory, *args], text=True, encoding='utf-8').strip()

def identity(raw):
    return sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()

def save(name, value):
    (result/name).write_text(json.dumps(value,indent=2)+'\n',encoding='utf-8',newline='\n')

for name,revision in [('worker',os.environ['GITHUB_SHA']),('canonical',contract['canonical']),
                      ('formal',contract['formal']),('native-loader','4242bf1879c6f38bc3a3e2f9ce9e295429f1c2cf')]:
    if git(root/name,'rev-parse','HEAD') != revision: raise ValueError(name)
for path,blob in contract['canonical_inputs'].items():
    if identity((root/'canonical'/path).read_bytes()) != blob: raise ValueError(path)
diff = subprocess.check_output(['git','-C','canonical','diff-tree','--no-commit-id','--name-only','-r',
                                contract['upstream'],contract['canonical']], text=True).splitlines()
expected = [entry['file'] for entry in contract['files'].values()]
if sorted(diff) != sorted(expected): raise ValueError('unexpected clean-fork change')
if git(root/'canonical','rev-parse','HEAD^') != contract['upstream']: raise ValueError('wrong upstream parent')
for name,entry in contract['files'].items():
    path=entry['file']
    content=(root/'canonical'/path).read_bytes()
    if identity(content)!=entry['gitblob'] or sha256(content).hexdigest()!=entry['sha256']: raise ValueError(path)
    if content!=(worker/path).read_bytes(): raise ValueError('clean fork differs from checked source')
loader = root/'native-loader'/native_loader
if identity(loader.read_bytes()) != '8c0b8fb00eb8392100d37c716d3695d96b1bbb6f': raise ValueError(loader)
native = runpy.run_path(str(loader))
native['TEMP'].mkdir(exist_ok=True)
lean = native['toolchain']()
os.environ['PATH'] = str(lean.parent) + os.pathsep + os.environ['PATH']
version = subprocess.check_output([lean,'--version'],text=True,encoding='utf-8').strip()
if 'version 4.33.1' not in version or '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' not in version: raise ValueError(version)
formal = root/'formal'
with (result/'cache.log').open('wb') as log:
    subprocess.run([lean.parent/'lake.exe','exe','cache','get'],cwd=formal,stdout=log,stderr=subprocess.STDOUT,check=True)
pins = {p['name']:p['rev'] for p in json.loads((formal/'lake-manifest.json').read_bytes())['packages'] if p['type']=='git'}
for pkg,rev in pins.items():
    if git(formal/'.lake/packages'/pkg,'rev-parse','HEAD')!=rev: raise ValueError(pkg)
if pins['mathlib'] != contract['mathlib']: raise ValueError(pins['mathlib'])
with Path(os.environ['GITHUB_ENV']).open('a',encoding='utf-8',newline='\n') as env:
    env.write('W382_LEAN_BIN='+str(lean.parent)+'\n')
save('platform.json',dict(commit=os.environ['GITHUB_SHA'],canonical=contract['canonical'],version=version,
     archive=native['ASSET'],lean_sha256=sha256(lean.read_bytes()).hexdigest(),formal=contract['formal'],locked=pins))

