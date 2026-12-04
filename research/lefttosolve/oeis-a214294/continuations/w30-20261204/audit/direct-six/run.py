"""Regenerate one normalized six-hole upper family and check every lower extension."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import time


def run(family, old, lifted, root, independent):
    here=Path(__file__).resolve().parent
    root.mkdir(parents=True,exist_ok=False)
    h=root/'upper.json'; masks=root/'interfaces.txt'
    start=time.monotonic()
    subprocess.run(['node','--max-old-space-size=3200',str(here/'six.mjs'),'catalogue',
                    str(old),str(lifted),family,str(h)], check=True)
    enumeration_time=round(time.monotonic()-start,2)
    start=time.monotonic()
    projection=subprocess.run(['node','--max-old-space-size=2400',str(here/'six.mjs'),'project',str(h),str(masks)],
                              check=True,text=True,capture_output=True)
    projection_time=round(time.monotonic()-start,2)
    meta=json.loads(projection.stdout)
    ints=[int(x,16) for x in masks.read_text().splitlines()]
    assert len(ints)==len(set(ints))=={'23':701,'24':15865,'33':19379}[family]
    assert ints==sorted(ints)
    columns=[''.join(str(((v>>j)&1)+2*((v>>(33+j))&1)) for j in range(33)) for v in ints]
    data=str(len(ints))+'\n'+'\n'.join(columns)+'\n'
    src=here.parent/'direct-lower'/'lower.cpp'; binary=root/'lower'
    command=['g++','-std=c++20','-O3',str(src),'-o',str(binary)]
    if independent: command.insert(3,'-DWHOLE_GROUP_CROSSCHECK')
    subprocess.run(command,check=True)
    start=time.monotonic()
    result=subprocess.run([str(binary),'--eight'],input=data,text=True,capture_output=True,check=True)
    lower_time=round(time.monotonic()-start,2)
    rows=result.stdout.splitlines()
    assert len(rows)==len(ints)
    fields=[r.split() for r in rows]
    assert all(len(f)==8 and int(f[0])==i and int(f[-1])==0 for i,f in enumerate(fields))
    (root/'branches.tsv').write_text(result.stdout)
    receipt={'family':family,'solver':'whole groups' if independent else 'physical pivot',
        'upper_sha256':sha256(h.read_bytes()).hexdigest(),'projection':meta,
        'branches_sha256':sha256(result.stdout.encode()).hexdigest(),
        'stages':{s:sum(f[1]==s for f in fields) for s in ['first','extraA','extraB','join']},
        'eligible_pairs':sum(int(f[-2]) for f in fields),'compatible_pairs':0,
        'summary':result.stderr.strip(),'timings_seconds':{'catalogue':enumeration_time,
            'projection':projection_time,'lower':lower_time}}
    (root/'receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')
    print(json.dumps(receipt))


if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('family',choices=['23','24','33'])
    for name in ['old','lifted','output']:p.add_argument(name,type=Path)
    p.add_argument('--independent',action='store_true')
    a=p.parse_args()
    run(a.family,a.old.resolve(),a.lifted.resolve(),a.output.resolve(),a.independent)
