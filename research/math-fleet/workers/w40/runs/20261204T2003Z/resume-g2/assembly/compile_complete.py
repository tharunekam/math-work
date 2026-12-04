"""Link the research modules and check the exact finite theorem.

The default imports the canonical reduction module on LEAN_PATH. The
--standalone option uses the literal H1 declaration from the pinned reduction
for machines without the Formal Conjectures dependencies installed.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile
import time

HERE=Path(__file__).resolve().parent
PACKET=HERE.parent.parent
REDUCTION='Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1'
MODULE='OMAReductions.R_'+REDUCTION.replace('.','_')
NAMESPACE='OMA.R_'+REDUCTION.replace('.','_')
EXPECTED_BLOB='bbf68921225f11cb14b6ef57171b2ef4841fdd2f'
AXIOMS={'propext','Classical.choice','Quot.sound'}

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def theorem_text():
    data=(PACKET/'checker/inputs/reductions'/(REDUCTION+'.lean')).read_bytes()
    key=hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()
    if key!=EXPECTED_BLOB:raise ValueError('Canonical reduction digest mismatch')
    text=data.decode()
    start=text.index('def H1 : Prop :=')
    return text[start:text.index('\n/--',start)].strip()+'\n'

def build(lean, path, module, check_axioms=False):
    cmd=[str(lean),'-j1','-s','131072','-o',module+'.olean',module+'.lean']
    start=time.monotonic()
    p=subprocess.run(cmd,cwd=path,env=dict(os.environ,LEAN_PATH=str(path)+os.pathsep+os.environ.get('LEAN_PATH','')),
                     text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    info={'command':cmd,'source_sha256':digest(path/(module+'.lean')),
          'exit_code':p.returncode,'elapsed_seconds':round(time.monotonic()-start,3),'stdout':p.stdout}
    if p.returncode or 'warning:' in p.stdout or 'sorryAx' in p.stdout:
        raise RuntimeError(json.dumps(info,indent=2))
    if check_axioms:
        marker="'W40Complete.solution' depends on axioms: ["
        if marker not in p.stdout:raise ValueError('Missing root axiom audit')
        found=set(p.stdout.split(marker)[1].split(']')[0].split(', '))
        if not found<=AXIOMS:raise ValueError(f'Unexpected axioms: {found}')
    info['olean_sha256']=digest(path/(module+'.olean'))
    return info

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('tree',type=Path);parser.add_argument('lean',type=Path)
    parser.add_argument('build',type=Path);parser.add_argument('receipts',type=Path)
    parser.add_argument('--standalone',action='store_true')
    args=parser.parse_args()
    tree=args.tree.resolve();out=args.build.resolve();lean=args.lean.resolve()
    nodes=json.loads(tree.read_bytes())['nodes']
    leaves=sorted(n for n,v in nodes.items() if v['status']=='solved')
    if len(leaves)!=150:raise ValueError('Expected exactly 150 disjoint leaves')
    base_sha=digest(out/'W40SemanticBase.olean')
    hashes={}
    for n in leaves:
        r=json.loads((args.receipts/(n+'.json')).read_text())
        module='W40Leaf'+n
        if r['exit_code']!=0 or r['base_olean_sha256']!=base_sha or r['olean_sha256']!=digest(out/(module+'.olean')):
            raise ValueError(f'Module/receipt mismatch for {n}')
        if r['generated_sha256']!=digest(out/(module+'.lean')):
            raise ValueError(f'Source/receipt mismatch for {n}')
        hashes[n]=r['generated_sha256']
    with tempfile.TemporaryDirectory() as tmp:
        tail=Path(tmp)/'tail'
        subprocess.run(['python3',str(HERE/'assemble_cover.py'),str(tree),str(out/'Cover.lean'),'--bindings',str(tail)],check=True)
        imports=['import Cover']+['import W40Leaf'+n for n in leaves]
        target='W40Exact.H1' if args.standalone else NAMESPACE+'.H1'
        if not args.standalone:imports.insert(0,'import '+MODULE)
        declaration=('namespace W40Exact\n'+theorem_text()+'end W40Exact\n') if args.standalone else ''
        root='\n'.join(imports)+'\n\n'+declaration+'\nnamespace W40Complete\n\n'
        root+='set_option maxRecDepth 8192 in\ntheorem solution : '+target+' := by\n'
        root+='  intro h hp h67 h78 hl hr\n'+tail.read_text()+'\nend W40Complete\n#print axioms W40Complete.solution\n'
        (out/'Complete.lean').write_text(root)
    receipt={'toolchain':subprocess.check_output([str(lean),'--version'],text=True).strip(),
             'target':REDUCTION+'.H1','reduction_git_blob':EXPECTED_BLOB,'standalone':args.standalone,
             'official_checker':False,'leaf_sources':hashes,'cover':build(lean,out,'Cover'),
             'root':build(lean,out,'Complete',True)}
    (out/'complete-receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')

if __name__=='__main__':
    main()
