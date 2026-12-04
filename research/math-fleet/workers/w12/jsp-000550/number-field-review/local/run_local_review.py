#!/usr/bin/env python3
"""Replay and independently reconstruct the degree-six 4/3 local filters."""
import argparse
import ast
import hashlib
import json
import math
import os
import subprocess
from pathlib import Path


def parse(text, tag):
    return [ast.literal_eval(line[len(tag)+1:]) for line in text.splitlines() if line.startswith(tag+' ')]


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--gp',default='gp')
    args=ap.parse_args()
    here=Path(__file__).resolve().parent
    general=here.parents[1]/'general'
    files=[general/'norm43_field.gp',here/'review_local_images.gp',here/'review_precision.gp']
    script='\n'.join(p.read_text() for p in files)
    run=subprocess.run([args.gp,'-fq','-s','250000000'],input=script,text=True,
                       stdout=subprocess.PIPE,stderr=subprocess.PIPE,check=True)
    if run.stderr:raise RuntimeError(run.stderr)
    source=(general/'norm43_places.txt').read_text()
    expected={p:(cols,vals) for p,cols,vals in parse(source,'PLACE')}
    bads=parse(run.stdout,'IMAGE')
    assert [d[0] for d in bads]==[2,3,5,7,181]
    for p,cols,vals,depths in bads:
        assert (cols,vals)==expected[p]
    coarse=json.loads((general/'norm43_twist_filter.json').read_text())
    # A Gray-code walk updates one basis column at each step.
    rows=parse(source,'PLACE');images=[0]*len(rows);history=[0]*len(rows);survivors=[]
    prev=0
    for i in range(1<<18):
        mask=i^(i>>1)
        bit=(mask^prev).bit_length()-1
        if bit>=0:
            for j,(_,cols,_) in enumerate(rows):
                images[j]^=cols[bit]
        prev=mask
        for j,(_,_,allowed) in enumerate(rows):
            if images[j] not in allowed:break
            history[j]+=1
        else:survivors.append(mask)
    assert sorted(survivors)==coarse['survivors']
    assert history==[rec[2] for rec in coarse['counts']]
    accepted={}
    precision={}
    for tag in ('FULL2','LCM2','LCM3'):
        table=parse(run.stdout,tag)
        assert len(table)==10
        accepted[tag]=[mask for mask,(ok,counts) in table if ok]
        precision[tag]={str(mask):counts for mask,(ok,counts) in table}
    expected_full2=parse((general/'norm43_controls.txt').read_text(),'DYADIC')
    assert accepted['FULL2']==[m for m,v in expected_full2 if v]
    specific=parse((general/'norm43_lcmplaces.txt').read_text(),'LCM')
    dirs=dict(parse(run.stdout,'DIRS'))
    for p,d,choices,masks in specific:
        assert dirs[p]==choices and accepted[f'LCM{p}']==masks
    intersection=sorted(set(accepted['FULL2'])&set(accepted['LCM2'])&set(accepted['LCM3']))
    assert intersection==[197633]
    global_controls=parse((general/'norm43_controls.txt').read_text(),'GLOBAL')
    expected_slopes=[]
    for q in range(101):
        for p in range(-200,201) if q else (1,):
            if math.gcd(p,q)!=1:continue
            h=81*p**6+192*p**5*q-600*p**3*q**3+192*p*q**5+144*q**6
            if h>=0 and math.isqrt(h)**2==h:expected_slopes.append([p,q])
    assert expected_slopes==[r[:2] for r in global_controls]
    assert math.lcm(*range(15,20))==math.lcm(*range(16,21))
    fs=files+[Path(__file__),general/'norm43_places.txt',general/'norm43_controls.txt',
              general/'norm43_lcmplaces.txt',general/'norm43_twist_filter.json']
    print(json.dumps(dict(source_sha256={p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in fs},
        coarse_counts=list(zip([p for p,_,_ in rows],history)),coarse_masks=sorted(survivors),
        bad_prime_cylinder_counts={str(p):d for p,_,_,d in bads},allowed=accepted,
        precision_counts=precision,LCM_intersection=intersection,
        local_slope_counts={str(p):len(v) for p,v in dirs.items()},
        known_hyperelliptic_slopes=global_controls,overlapping_LCM=math.lcm(*range(15,20))),indent=2))


if __name__=='__main__':
    main()
