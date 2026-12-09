"""Replay the universal 53 cofactor theorem using the archived pinned Dirichlet proof."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import time

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('progression', type=Path, help='Extracted A239207 archive progression directory')
parser.add_argument('--lean', default='lean')
parser.add_argument('--checker', default='leanchecker')
parser.add_argument('--artifact-root', type=Path, help='Override lib/lean for a split Lean installation')
parser.add_argument('--receipt', type=Path, default=Path('universal-replay.json'))
args = parser.parse_args()
source = Path(__file__).resolve().parent
package = args.progression.resolve()
artifacts = (args.artifact_root or (Path(subprocess.check_output([args.lean, '--print-prefix'], text=True).strip())/'lib/lean')).resolve()
version = subprocess.check_output([args.lean, '--version'], text=True).strip()
if '4.33.1' not in version or '819816b2e0a3' not in version:
    raise SystemExit('Unexpected Lean release: ' + version)
modules = ['CofactorCRT', 'UniversalSeedCore', 'UniversalSeedOdd', 'CofactorDirichlet', 'CofactorProgression']
required = {'positive': ['PartitionPositiveAPI', 'PartitionTailModulus', 'PartitionPositiveCatalog', 'PartitionCatalogPositive'], 'dirichlet/accession/checked-objects': ['PartitionTailNegativeResidue', 'DirichletPrerequisites', 'DirichletOriginal']}
facets = ['.olean', '.olean.private', '.olean.server', '.ir.sig', '.ir']
receipt = {'lean': version, 'source_sha256': {}, 'input_sha256': {}, 'checks': []}

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

with tempfile.TemporaryDirectory(prefix='cofactor-universal-') as temp:
    work = Path(temp)
    paths = {}
    for root in ['Init', 'Lean', 'Std', 'Lake', 'LeanChecker']:
        for obj in [artifacts/(root+'.olean'), *(artifacts/root).rglob('*.olean')]:
            if obj.is_file():
                name = '.'.join(obj.relative_to(artifacts).with_suffix('').parts)
                stem = str(obj.with_suffix(''))
                paths[name] = [[str(obj)], [stem+e for e in ['.ir.sig','.ir'] if Path(stem+e).is_file()]]
    for folder, names in required.items():
        for name in names:
            for suffix in facets:
                f = package/folder/(name+suffix)
                receipt['input_sha256'][str(f.relative_to(package))] = sha(f)
                (work/f.name).symlink_to(f)
            paths[name] = [[str(work/(name+'.olean'))],[str(work/(name+'.ir.sig')), str(work/(name+'.ir'))]]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(work),str(artifacts)]), LEAN_NUM_THREADS='1', MALLOC_ARENA_MAX='1')
    for name in modules:
        f = source/(name+'.lean')
        shutil.copy2(f,work/f.name)
        receipt['source_sha256'][f.name] = sha(f)
        setup = work/(name+'.setup.json')
        setup.write_text(json.dumps(dict(name=name,isModule=True,importArts=paths,dynlibs=[],plugins=[],options={})))
        for cmd in [[args.lean,'-j1','--setup='+str(setup),'-DElab.async=false','-DwarningAsError=true','-o',name+'.olean',f.name],[args.checker,'--verbose',name]]:
            start = time.monotonic()
            run = subprocess.run(cmd,cwd=work,env=env,capture_output=True,text=True)
            receipt['checks'].append(dict(command=cmd,exit=run.returncode,seconds=round(time.monotonic()-start,3),stdout=run.stdout,stderr=run.stderr))
            args.receipt.write_text(json.dumps(receipt,indent=2)+'\n')
            print(name,Path(cmd[0]).name,run.returncode,flush=True)
            if run.returncode:
                raise SystemExit(run.stdout+run.stderr)
        paths[name] = [[str(work/(name+'.olean'))],[str(work/(name+'.ir.sig')), str(work/(name+'.ir'))]]
