"""Import the upstream H1 module and link the authenticated 150 compiled research proofs."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

HERE=Path(__file__).resolve().parent
ASSEMBLY=HERE.parent/'assembly'
sys.path.insert(0,str(ASSEMBLY))
from research_job import extract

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
    subprocess.run([sys.executable,str(ASSEMBLY/'compile_complete.py'),str(tree/'TREE.json'),compiler,str(terms),str(records)],check=True,env=env)
    report=json.loads((terms/'complete-receipt.json').read_bytes())
    if report['standalone'] or report['root']['exit_code']!=0:raise ValueError('Canonical import required')
if __name__=='__main__':execute()
