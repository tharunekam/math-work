"""Check generated fourfold inverse blocks with pinned Lean; tally their exact kernel receipts."""
from hashlib import sha256
import json
from math import comb
import os
from pathlib import Path
import shutil
import subprocess
import sys
import time

from build_fourth_decoder import write
from split_fourth_decoder import split
from depth15_hosted import RECEIPTS, push_file

PROBLEM=Path(__file__).resolve().parent
STAGE=Path(os.environ['STAGE'])
NAME='ThreeHalvesFourthWindow47'


def check(module):
    unit=module+'.lean'
    digest=sha256((STAGE/unit).read_bytes()).hexdigest()
    args=['-j1','-DElab.async=false','-o',module+'.olean',unit]
    started=time.monotonic()
    command='lean '+' '.join(args)
    print(digest+'  '+unit+'\n'+command,flush=True)
    p=subprocess.run([os.environ['LEAN_BIN'],*args],cwd=STAGE,text=True,
                     stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    print(p.stdout,end='',flush=True)
    p.check_returncode()
    if any(t in p.stdout for t in ['warning:','error:','sorryAx']):
        raise RuntimeError('unexpected proof audit: '+p.stdout)
    return dict(module=module,source_sha256=digest,command=command,stdout=p.stdout,
                exit_status=p.returncode,seconds=round(time.monotonic()-started,3))


def initialize():
    STAGE.mkdir(parents=True,exist_ok=True)
    for m in ['RationalPowerOrder','OrderedSumCheck','WordDecoder']:
        shutil.copyfile(PROBLEM/'power-kernel'/(m+'.lean'),STAGE/(m+'.lean'))
    write(STAGE,47)
    split(STAGE,47)
    return [check(m) for m in ['RationalPowerOrder','OrderedSumCheck','WordDecoder',NAME+'Data']]


def shard(i):
    common=initialize()
    logs=[]
    artifact=STAGE/'block-certificate'
    artifact.mkdir(exist_ok=True)
    for first in range(i,27,3):
        name=NAME+f'First{first:02d}'
        record=check(name)
        assert "'Erdos41."+NAME+'.first_'+str(first)+"'" in record['stdout']
        logs.append(record)
        for path in STAGE.glob(name+'.olean*'):
            shutil.copyfile(path,artifact/path.name)
        for path in STAGE.glob(name+'.ir*'):
            shutil.copyfile(path,artifact/path.name)
    summary=dict(rank=4,exponents=[21,47],first_indices=list(range(i,27,3)),blocks=logs,
                 common=common,source_commit=os.environ['GITHUB_SHA'],lean=os.environ['PINNED_VERSION'])
    (artifact/f'shard{i}.json').write_text(json.dumps(summary,indent=2)+'\n')


def tally(artifacts):
    common=initialize()
    imports=[]
    rows=[]
    for i in range(3):
        st=json.loads((artifacts/f'shard{i}.json').read_text())
        assert st['source_commit']==os.environ['GITHUB_SHA']
        assert st['first_indices']==list(range(i,27,3))
        assert [(r['module'],r['source_sha256']) for r in common]==[(r['module'],r['source_sha256']) for r in st['common']]
        rows.extend(st['blocks'])
        for first in st['first_indices']:
            unit=NAME+f'First{first:02d}'
            assert any(r['module']==unit and r['source_sha256']==sha256((STAGE/(unit+'.lean')).read_bytes()).hexdigest() for r in st['blocks'])
            assert (artifacts/(unit+'.olean')).is_file()
            for f in artifacts.glob(unit+'.*'):
                shutil.copyfile(f,STAGE/f.name)
            imports.append(first)
    assert sorted(imports)==list(range(27))
    final=check(NAME)
    expected="'Erdos41."+NAME+".finite_b4' depends on axioms: [propext, Quot.sound]"
    assert final['stdout'].strip()==expected
    receipt=dict(scope='Finite order-four property for every exponent in [21,47]',
                 count=comb(30,4),exponents=[21,47],lean=os.environ['PINNED_VERSION'],
                 source_commit=os.environ['GITHUB_SHA'],exit_status=0,common=common,blocks=rows,
                 final=final,workflow='https://github.com/'+os.environ['GITHUB_REPOSITORY']+
                 '/actions/runs/'+os.environ['GITHUB_RUN_ID'])
    push_file(RECEIPTS/'three-halves-fourth-window47-kernel.json',receipt,
              'Erdos41: kernel-certify all 27,405 four-term sums on exponents 21 to 47 (root 1 sorry)')


if __name__=='__main__':
    if sys.argv[1]=='tally':
        tally(Path(sys.argv[2]).resolve())
    else:
        shard(int(sys.argv[1]))
