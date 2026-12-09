"""Replay the binary proof archive with unmodified Lean 4.33.1.

Pass the JSON manifest directory and the private-native-objects.tar.gz beside it.
The installed 'lean' and 'leanchecker' commands must be available on PATH.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tarfile
import tempfile

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def run(command, directory, env):
    result = subprocess.run(command, cwd=directory, env=env, text=True, capture_output=True)
    receipt = dict(command=command, exit=result.returncode, stdout=result.stdout, stderr=result.stderr)
    print(json.dumps(receipt), flush=True)
    if result.returncode:
        raise SystemExit(result.returncode)
    return result.stdout.strip()

parser = argparse.ArgumentParser()
parser.add_argument('packet', type=Path)
parser.add_argument('archive', type=Path)
opts = parser.parse_args()
packet = opts.packet.resolve()
pin = json.loads((packet/'manifest.json').read_text())
expected = json.loads((packet/'provenance'/'object-sha256.json').read_text())
if digest(opts.archive) != pin['object_bundle_sha256']:
    raise SystemExit('object archive digest mismatch')
with tempfile.TemporaryDirectory() as tmp:
    stage = Path(tmp)
    with tarfile.open(opts.archive) as archive:
        files = archive.getmembers()
        if any(not elem.isfile() or Path(elem.name).parts != ('objects',Path(elem.name).name) for elem in files):
            raise SystemExit('invalid object archive member')
        archive.extractall(stage, filter='data')
    objects = stage/'objects'
    if {f.name:digest(f) for f in objects.iterdir()} != expected:
        raise SystemExit('runtime module hashes differ')
    env = dict(os.environ, LEAN_PATH=str(objects), LEAN_NUM_THREADS='1')
    version=run(['lean','--version'],stage,env)
    if pin['lean_git_commit'] not in version:
        raise SystemExit('compiler differs from original pin')
    official=Path(run(['lean','--print-prefix'],stage,env))/'lib'/'lean'
    # LEAN_PATH can optionally place a bit-identical RAM cache of stock Init first.
    core_cache=os.environ.get('REPLAY_STOCK_CORE_CACHE')
    env['LEAN_PATH']=os.pathsep.join([str(objects), *([core_cache] if core_cache else []),str(official)])
    for n in ['CanonicalExponent','FactorDirect','CanonicalSeedLevel','CanonicalBinaryRoot',
              'CanonicalBinaryEndpoints','ExplicitPrimeTrial','CanonicalBinaryExplicit',
              'Registered2657Binary','BinarySixCanonical','ExactBinaryAudit']:
        run(['leanchecker','--verbose',n], objects, env)
    audit = packet/'source'/'ExactBinaryAudit.lean'
    official_setup = {}
    for root in [official,*([Path(core_cache)] if core_cache else []),objects]:
        for f in root.rglob('*.olean'):
            key = '.'.join(f.relative_to(root).with_suffix('').parts)
            base = str(f.with_suffix(''))
            official_setup[key]=[[str(f)],[base+'.ir.sig',base+'.ir']]
    setup=stage/'audit.setup.json'
    setup.write_text(json.dumps(dict(name='ExactBinaryAudit',isModule=True,importArts=official_setup,
                                     dynlibs=[],plugins=[],options={})))
    run(['lean','-j1','--setup='+str(setup),'-DElab.async=false','-DwarningAsError=true',str(audit)],stage,env)
