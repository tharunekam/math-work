"""Import the upstream H1 module and link the authenticated 150 compiled research proofs."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from unittest.mock import patch

HERE=Path(__file__).resolve().parent
ASSEMBLY=HERE.parent/'assembly'
sys.path.insert(0,str(ASSEMBLY))
from research_job import extract
import compile_complete


def compile_with_module_docstring(tree, compiler, terms, records, env):
    base_build = compile_complete.build

    def build(lean, path, module, check_axioms=False):
        if module == 'Complete':
            source = path / 'Complete.lean'
            body = source.read_text()
            heading = '\nnamespace W40Complete\n'
            if body.count(heading) != 1:
                raise ValueError('Could not locate the generated root namespace')
            doc = '\n/-! # Finite case proof of the canonical Erdős 107 reduction -/\n'
            source.write_text(body.replace(heading, doc + heading))
        return base_build(lean, path, module, check_axioms)

    arguments = [str(ASSEMBLY / 'compile_complete.py'), str(tree), compiler, str(terms), str(records)]
    with patch.object(compile_complete, 'build', build), patch.object(sys, 'argv', arguments), \
         patch.dict(os.environ, LEAN_PATH=env['LEAN_PATH']):
        compile_complete.main()

def execute():
    p=argparse.ArgumentParser(description=__doc__)
    for n in ('formal','upstream','artifacts','work'):
        p.add_argument(n,type=Path)
    args=p.parse_args()
    fc=args.formal.resolve()
    work=args.work.resolve()
    work.mkdir(parents=True,exist_ok=True)
    terms=work/'terms'; records=work/'receipts'; deps=work/'canonical'; tree=work/'tree'
    for path in [terms,records,deps,tree]:path.mkdir(exist_ok=True)
    compiler=subprocess.check_output(['elan','which','lean'],cwd=fc,text=True).strip()
    paths=subprocess.check_output(['lake','env','printenv','LEAN_PATH'],cwd=fc,text=True).strip().split(os.pathsep)
    search=[str(deps)]+[str((fc / path).resolve()) for path in paths if path]
    env=dict(os.environ,LEAN_PATH=os.pathsep.join(search))
    subprocess.run([sys.executable, str(HERE/'canonical_prerequisites.py'),str(args.upstream.resolve()),str(fc),compiler,str(deps)],env=env,check=True)
    manifest=json.loads((HERE/'verified-geometric-sources.json').read_bytes())['module_files']
    shards=sorted(args.artifacts.resolve().glob('w40-geometry-leaves-*'))
    if len(shards)!=12:raise ValueError('Twelve verified shards required')
    for shard in shards:
        for folder,dest in [('build',terms),('receipts',records)]:
            for file in (shard/folder).iterdir():
                target=dest/file.name
                if file.suffix=='.lean' and hashlib.sha256(file.read_bytes()).hexdigest()!=manifest.get(file.name):
                    raise ValueError('Source digest mismatch '+file.name)
                if target.exists():
                    if not file.name.startswith(('W40SemanticBase','base')):
                        raise ValueError('Duplicated leaf '+file.name)
                    if file.name.startswith('W40SemanticBase') and target.read_bytes()!=file.read_bytes():
                        raise ValueError('Inconsistent base')
                else:os.link(file,target)
    extract(tree)
    compile_with_module_docstring(tree/'TREE.json', compiler, terms, records, env)
    report=json.loads((terms/'complete-receipt.json').read_bytes())
    if report['standalone'] or report['root']['exit_code']!=0:raise ValueError('Canonical import required')
    source = HERE.parent.parent / 'proofs' / (report['target'] + '.lean')
    shutil.copyfile(source, terms / 'WorkerSolution.lean')
    with patch.dict(os.environ, LEAN_PATH=env['LEAN_PATH']):
        receipt = compile_complete.build(Path(compiler), terms, 'WorkerSolution')
    expected = "'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]"
    if receipt['stdout'].strip() != expected:
        raise ValueError('Unexpected worker theorem axiom report: ' + receipt['stdout'])
    receipt.update(worker_path='proofs/' + source.name, target=report['target'],
                   reduction_git_blob=report['reduction_git_blob'], toolchain=report['toolchain'],
                   complete_source_sha256=report['root']['source_sha256'],
                   complete_olean_sha256=report['root']['olean_sha256'], official_checker=False)
    (terms / 'worker-receipt.json').write_text(json.dumps(receipt, indent=2) + '\n')
if __name__=='__main__':execute()
