"""Rebuild this frozen three-module research chain in a private project using local pinned inputs."""
import datetime
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

root = Path('/workspace/scratch/9b970b7031c0')
base = root / 'work/mo364725/resume-2316'
project = base / 'lean-project'
evidence = base / 'lean-validation'
runtime = Path('/workspace/scratch/993f2fea07fd/lean-env')
template = runtime / 'formal-conjectures'
frozen = root / 'math-work-w01/research/math-fleet/workers/w01/runs/20261203-9b970b7031c0-mo364725/general-phase3/gluing'
receipt = json.loads((frozen / 'receipt.json').read_text())
manifest = json.loads((frozen / 'manifest.json').read_text())
pin = manifest['pinned_runtime']['formal_conjectures']
log = []
start = datetime.datetime.now(datetime.timezone.utc).isoformat()
def cmd(args, cwd=project):
    args = list(map(str, args))
    print('+', ' '.join(args), flush=True)
    result = subprocess.run(args, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    print(result.stdout, end='', flush=True)
    log.append(dict(cwd=str(cwd),argv=args,exit=result.returncode,output=result.stdout))
    if result.returncode:
        raise RuntimeError(f'Command returned {result.returncode}')
    return result.stdout.strip()
def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
def save(state):
    record = dict(started_at=start,updated_at=datetime.datetime.now(datetime.timezone.utc).isoformat(),state=state,commands=log,pins=manifest['pinned_runtime'],canonical_statement_git_blob=receipt['statement_blob'],canonical_oma_main='b87ab6031df2ff47789d70a5f47be963818bfe2d',source_receipt_sha256=sha(frozen/'receipt.json'),frozen_manifest_sha256=sha(frozen/'manifest.json'),file_hashes=verified,scope='Strict separate research modules with canonical definition and R1 helper bodies; these files do not prove the original theorem and are distinct from submitting candidate bytes to tools/check.sh.')
    (evidence/'receipt.json').write_text(json.dumps(record,indent=2)+'\n')

verified = {}
try:
    for rel, expected in manifest['files'].items():
        digest=sha(frozen/rel)
        assert digest==expected,rel
        verified[rel]=digest
    assert cmd(['findmnt','-T',str(template),'-n','-o','OPTIONS']).split(',')[0]=='ro'
    assert cmd(['findmnt','-T',str(project),'-n','-o','OPTIONS']).split(',')[0]=='rw'
    assert cmd(['git','-C',template,'rev-parse','HEAD'])==pin
    if not (project/'.git').exists():
        cmd(['git','init','-q','.'])
    objects=template/'.git/objects'
    (project/'.git/objects/info/alternates').write_text(str(objects)+'\n')
    if (template/'.git/shallow').exists():
        shutil.copyfile(template/'.git/shallow',project/'.git/shallow')
    cmd(['git','checkout','-q','--detach',pin])
    assert cmd(['git','rev-parse','HEAD'])==pin
    assert not cmd(['git','status','--porcelain','--untracked-files=no'])
    assert (project/'lean-toolchain').read_text().strip()=='leanprover/lean4:v4.33.1'
    assert cmd(['lean','--githash'])==manifest['pinned_runtime']['Lean_commit']
    libs=template/'.lake/packages'
    assert cmd(['git','-C',libs/'mathlib','rev-parse','HEAD'])==manifest['pinned_runtime']['mathlib']
    lake_dir=project/'.lake'
    lake_dir.mkdir(exist_ok=True)
    pkg_link=lake_dir/'packages'
    if not pkg_link.exists():
        pkg_link.symlink_to(libs,target_is_directory=True)
    assert pkg_link.resolve()==libs
    (lake_dir/'build').mkdir(exist_ok=True)
    work=lake_dir/'research/gluing'
    work.mkdir(parents=True,exist_ok=True)
    roots=[p/'.lake/build/lib/lean' for p in sorted(libs.iterdir()) if (p/'.lake/build/lib/lean').is_dir()]
    os.environ['LEAN_PATH']=os.pathsep.join(map(str,[work,*roots]))
    (evidence/'lean-path.txt').write_text(os.environ['LEAN_PATH']+'\n')
    files={**{k:frozen/'prerequisites'/(k+'.lean') for k in receipt['modules']},'Gluing':frozen/'Gluing.lean'}
    for mod,source in files.items():
        expected=receipt['source_sha256'] if mod=='Gluing' else receipt['modules'][mod]
        assert sha(source)==expected, mod
        target=work/(mod+'.lean')
        target.parent.mkdir(exist_ok=True)
        shutil.copyfile(source,target)
        cmd(['lean','-DautoImplicit=false','-DrelaxedAutoImplicit=false','-o',mod+'.olean',mod+'.lean'],work)
    decls = ['W01MO364725.Gluing.'+s for s in ('acyclic_inter_of_union','acyclic_union_of_inter','acyclic_union_iff_inter','isComplex_union','hasDim_union_of_card_le')]
    (work/'Audit.lean').write_text('import Gluing\n'+''.join('#print axioms '+d+'\n' for d in decls))
    audit=cmd(['lean','-DautoImplicit=false','-DrelaxedAutoImplicit=false','Audit.lean'],work)
    assert audit.splitlines()==receipt['axioms']
    save('verified')
except BaseException:
    save('failed')
    raise
