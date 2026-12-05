"""Check exact uniform-family or finite mixed-edge lemmas and preserve original Lean output."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import time


THEOREMS={
    'UniformSparseHalf': ['VegaUniform.uniform_sparse_half','VegaUniform.cost_identity'],
    'ThreeBallKernels': ['VegaThreeBall.center_value','VegaThreeBall.mixed_bound'],
    'FourBallKernels': ['VegaFourBall.center_value','VegaFourBall.mixed_bound'],
    'FourBallSelectors': ['VegaFourBall.exact_edges','VegaFourBall.original_mixed_bound',
                          'VegaFourBall.allocation_mass','VegaFourBall.allocation_fits'],
    'BallRealBounds': ['VegaFourBall.row_feasible','VegaFourBall.row_mass','VegaFourBall.real_mixed_bound'],
}


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run(lean, source, out, import_dirs):
    name=source.stem
    out.mkdir(parents=True,exist_ok=True)
    source=source.resolve()
    obj=out/(name+'.olean')
    env=dict(os.environ)
    if import_dirs:
        paths=[str(p.resolve()) for p in import_dirs]
        if env.get('LEAN_PATH'):
            paths.append(env['LEAN_PATH'])
        env['LEAN_PATH']=os.pathsep.join(paths)
    version=subprocess.check_output([lean,'--version'],env=env,text=True).strip()
    assert 'version 4.33.1,' in version and '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in version
    original=source.read_bytes()
    args=[lean,'-j1','-DautoImplicit=false','-o',str(obj.resolve()),source.name]
    start=time.monotonic()
    result=subprocess.run(args,cwd=source.parent,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    duration=round(time.monotonic()-start,3)
    (out/(name+'.log')).write_bytes(result.stdout)
    print(result.stdout.decode(),end='',flush=True)
    if result.returncode:
        raise SystemExit(result.returncode)
    text=result.stdout.decode()
    assert 'sorryAx' not in text and 'error:' not in text and original==source.read_bytes()
    axioms={}
    for thm in THEOREMS[name]:
        row=next(line for line in text.splitlines() if line.startswith("'"+thm+"' "))
        if 'does not depend on any axioms' in row:
            used=[]
        else:
            match=re.search(r'depends on axioms: \[([^\]]*)\]',row)
            assert match,row
            used=[x.strip() for x in match[1].split(',') if x.strip()]
        assert set(used)<={'propext','Classical.choice','Quot.sound'}
        axioms[thm]=used
    receipt={'source':source.name,'lean':version,'command':args,'native_exit':result.returncode,
             'duration_seconds':duration,'source_bytes':len(original),'source_sha256':sha(source),
             'object_bytes':obj.stat().st_size,'object_sha256':sha(obj),
             'stdout_sha256':hashlib.sha256(result.stdout).hexdigest(),'axioms':axioms}
    for dependency in ('ThreeColors','FourBallKernels','FourBallSelectors','Transport'):
        objects=[p/(dependency+'.olean') for p in import_dirs if (p/(dependency+'.olean')).is_file()]
        if objects and dependency!=name:
            receipt[dependency+'.olean_sha256']=sha(objects[0])
    (out/(name+'.json')).write_text(json.dumps(receipt,indent=2)+'\n')
    print(json.dumps(receipt),flush=True)


if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('lean')
    ap.add_argument('source',type=Path)
    ap.add_argument('output',type=Path)
    ap.add_argument('--import-dir',type=Path,action='append',default=[])
    a=ap.parse_args()
    run(a.lean,a.source,a.output.resolve(),a.import_dir)
