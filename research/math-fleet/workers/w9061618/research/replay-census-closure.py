"""Rebuild the census proof from source in an empty directory using Lean 4.33.1."""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import json
import os
import re
import shlex
import shutil
import subprocess
import sys

parser = ArgumentParser(description=__doc__)
parser.add_argument('kernel', type=Path)
parser.add_argument('sources', type=Path)
parser.add_argument('evidence', type=Path)
parser.add_argument('--depth', type=int, default=4)
parser.add_argument('--source-commit', required=True)
args = parser.parse_args()
if not re.fullmatch('[a-f0-9]{40}', args.source_commit):
    parser.error('expected a full source commit')
out = args.evidence.resolve()
if out.exists() and any(out.iterdir()):
    parser.error('fresh evidence directory required')
out.mkdir(exist_ok=True, parents=True)
source = args.sources.resolve()
kernel = args.kernel.resolve()
version = subprocess.check_output([str(kernel),'--version'],text=True)
assert '4.33.1' in version and '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in version, version
(out/'lean-version.txt').write_text(version)
(out/'commit.txt').write_text(args.source_commit+'\n')
modules = """E19Incidence E19Canonical E19MaskKey E19Select E19Transpose E19MaskDisjoint
E19FreshMask E19Unordered E19GeometricExtension E19MarkedSelection E19NumericalCapture
E19RepresentativeTable E19AutomaticExtension E19TransportExtension E19LayerWitness
E19CensusInvariants E19CensusAdvance E19CensusInduction""".split()
for name in modules:
    shutil.copyfile(source/(name+'.lean'),out/(name+'.lean'))
    cmd = [str(kernel),'-j1','-DwarningAsError=true','-DElab.async=false','--json','-o',name+'.olean',name+'.lean']
    (out/(name+'.command')).write_text('LEAN_PATH=. '+shlex.join(cmd)+'\n')
    with (out/(name+'.stdout')).open('wb') as stdout,(out/(name+'.stderr')).open('wb') as stderr:
        rc = subprocess.run(cmd,cwd=out,env={**os.environ,'LEAN_PATH':'.'},stdout=stdout,stderr=stderr).returncode
    (out/(name+'.exit')).write_text(str(rc)+'\n')
    assert rc==0 and not (out/(name+'.stderr')).read_bytes(), name
    messages = [json.loads(line) for line in (out/(name+'.stdout')).read_text().splitlines()]
    assert all(x['severity']=='information' and ('does not depend on any axioms' in x['data'] or
        (m:=re.search(r'depends on axioms: \[([^\]]*)\]',x['data'])) and
        set(m[1].split(', '))<={'propext','Classical.choice','Quot.sound'}) for x in messages), name
    print('Structural module',name,'accepted',flush=True)
cmd=[sys.executable,str(source/'check-census-layers.py'),str(kernel),str(out),'--depth',str(args.depth)]
(out/'generated.command').write_text(shlex.join(cmd)+'\n')
r=subprocess.run(cmd)
(out/'generated.exit').write_text(str(r.returncode)+'\n')
r.check_returncode()
assert all(line.strip()=='0' for file in out.glob('*.exit') for line in file.read_text().splitlines())
manifest={p.name:sha256(p.read_bytes()).hexdigest() for p in sorted(out.iterdir())
          if p.is_file() and p.suffix!='.olean'}
(out/'manifest.json').write_text(json.dumps(manifest,indent=2)+'\n')
