"""Compile the finite level-18 interval certificate. Optionally rebuild its canonical application."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tarfile

if os.name == "nt":
    sys.stdout.reconfigure(encoding="utf-8")
    sys.stderr.reconfigure(encoding="utf-8")

source = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('stage', type=Path)
parser.add_argument('--canonical-packet', type=Path, help='SHA-bound 263-exclusion proof packet in the swarm repository')
args = parser.parse_args()
stage = args.stage.resolve()
stage.mkdir(parents=True, exist_ok=True)
manifest = json.loads((source/'interval-manifest.json').read_text())
archive = source/'interval-sources.tar.gz'
def digest(data):
    return hashlib.sha256(data).hexdigest()
if digest(archive.read_bytes()) != manifest['archive_sha256']:
    raise ValueError('Certificate source archive has changed')
with tarfile.open(archive,'r:gz') as entries:
    if entries.getnames() != list(manifest['source_sha256']):
        raise ValueError('Source manifest mismatch')
    for entry in entries:
        if not entry.isfile() or Path(entry.name).name != entry.name:
            raise ValueError('Unexpected source archive member')
        data = entries.extractfile(entry).read()
        if digest(data) != manifest['source_sha256'][entry.name]:
            raise ValueError('Source hash mismatch for '+entry.name)
        (stage/entry.name).write_bytes(data)
paths = [str(Path(p).resolve()) for p in os.environ.get('LEAN_PATH','').split(os.pathsep) if p]
env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(stage), *paths]))
receipt = {'source_commit': env.get('GITHUB_SHA'), 'source_sha256': manifest['source_sha256'], 'checks': []}
def run(cmd):
    result = subprocess.run(cmd,env=env,cwd=stage,capture_output=True,encoding='utf-8')
    receipt['checks'].append(dict(command=cmd,exit=result.returncode,stdout=result.stdout,stderr=result.stderr))
    (stage/'interval-receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')
    if result.stdout or result.stderr: print(result.stdout,result.stderr,flush=True)
    result.check_returncode()
    return result.stdout.strip()
if manifest['lean_commit'] not in run(['lean','--version']):
    raise ValueError('Unrecognized Lean release')
def compile_module(n):
    return run(['lean','-j1','-DElab.async=false','-DwarningAsError=true','-o',n+'.olean',n+'.lean'])
for n in manifest['modules']:
    compile_module(n)
run(['leanchecker','--verbose',*manifest['modules']])
if args.canonical_packet:
    packet = args.canonical_packet.resolve()
    if digest((packet/'Extended53CanonicalExclusions.lean').read_bytes()) != manifest['old_exclusions_source_sha256']:
        raise ValueError('Canonical exclusion source hash mismatch')
    run([sys.executable, '-I', '-X', 'utf8', str(packet/'replay.py'), str(stage), '--resume', '--kernel', 'none'])
    n = manifest['canonical_module']
    compile_module(n)
    run(['leanchecker','--verbose',n])
    a = stage/'IntervalCanonicalAudit.lean'
    a.write_text('import '+n+'\n#print axioms Extended53.excluded_intervals\n')
    audit=run(['lean','-j1','-DwarningAsError=true',a.name])
    if audit != "'Extended53.excluded_intervals' depends on axioms: [propext, Classical.choice, Quot.sound]":
        raise ValueError('Unexpected canonical theorem axiom output: '+audit)
