"""Replay the exact minimum-depth statements against the pinned Lean 4.33.1 kernel."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess

FIELDS = [('aSign',3),('cSign',6),('detSign',9)]
PIN = '819816b2e0a3bf405af45ae5c7af2491d8f5bee6'
AXIOMS = '[propext, Classical.choice, Quot.sound]'


def compile_module(lean, source, objects, env):
    name = source.stem
    output = objects/(name+'.olean')
    tmp = objects/(name+'.pending.olean')
    tmp.unlink(missing_ok=True)
    result = subprocess.run([lean,'-j1','-o',str(tmp),source.name],
                            cwd=source.parent, env=env, text=True, capture_output=True)
    msg = ' '.join((result.stdout+result.stderr).split())
    if result.returncode or 'error:' in msg or 'sorryAx' in msg or not tmp.is_file():
        raise RuntimeError(f'{source}: {result.returncode} {msg}')
    with tmp.open('rb') as stream:
        if stream.read(5) != b'olean':
            raise RuntimeError(f'Incomplete Lean output for {source}')
    tmp.replace(output)
    return msg


def replay(lean, modules, proofs, objects, cases):
    objects.mkdir(parents=True,exist_ok=True)
    env = dict(os.environ,LEAN_PATH=str(objects))
    version = subprocess.check_output([lean,'--version'],text=True).strip()
    if PIN not in version:
        raise ValueError('Choose the official Lean 4.33.1 executable')
    here = Path(__file__).resolve().parent
    compile_module(lean, modules/'W100IntervalCommon.lean', objects, env)
    for name in ['DepthPath','ExactDepth']:
        compile_module(lean,here/(name+'.lean'),objects,env)
    results=[]
    for i in cases:
        data=f'W100Data{i}'
        compile_module(lean,modules/(data+'.lean'),objects,env)
        for field,positive in FIELDS:
            pos = f'W100Proof{i}_verified_{positive}'
            neg = f'PathCase{i}_{field}'
            name = f'ExactCase{i}_{field}'
            compile_module(lean,modules/(pos+'.lean'),objects,env)
            compile_module(lean,proofs/(neg+'.lean'),objects,env)
            src=proofs/(name+'.lean')
            message=compile_module(lean,src,objects,env)
            probe=subprocess.run([lean,'-j1','--stdin'],cwd=objects,env=env,text=True,capture_output=True,
                input=f'import {name}\n#print axioms SpectralAudit.Case{i}.{field}_valid_iff\n')
            again=' '.join((probe.stdout+probe.stderr).split())
            if probe.returncode or message != again or not again.endswith(AXIOMS):
                raise RuntimeError(f'{name}: fresh import failed: {again}')
            record={'case':i,'field':field,'source_sha256':hashlib.sha256(src.read_bytes()).hexdigest(),
                    'axioms':again}
            results.append(record)
            print(json.dumps(record),flush=True)
            for part in [pos,neg,name]:
                (objects/(part+'.olean')).unlink()
        (objects/(data+'.olean')).unlink()
    (objects/'exact-depth-receipt.json').write_text(json.dumps({'lean':version,'cases':results},indent=2)+'\n')


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    for label in ['lean','modules','proofs','objects']: ap.add_argument(label,type=Path)
    ap.add_argument('--cases',type=int,choices=range(1,10),nargs='+',default=list(range(1,10)))
    a=ap.parse_args()
    replay(*[p.resolve() for p in [a.lean,a.modules,a.proofs,a.objects]],a.cases)
