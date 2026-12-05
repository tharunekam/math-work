"""Rebuild the compact weight-nine certificate from its deterministic grid and manifest.

The two collision divisors only determine the sampling order and rejections.
The existing independent verifier checks every final pair against the full
relevant cofactor, so it does not need to trust those sampling hints.
"""
from argparse import ArgumentParser
from functools import cache
import importlib.util
import json
from math import gcd
from pathlib import Path
import subprocess
import sys
import zipfile

HERE=Path(__file__).resolve().parent
sys.set_int_max_str_digits(0)

def module(name,filename):
    spec=importlib.util.spec_from_file_location(name,HERE/filename)
    result=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(result)
    return result

def grid(parity,bound):
    f=[0,1]
    for i in range(2,bound+1):
        f.append(f[-2]+f[-1])
    points={}
    for s in range(2,bound+1):
        for t in range(2,bound+1):
            odds=f[s]%2+f[t]%2
            if odds and odds%2!=parity:
                points.setdefault(f[s]+f[t]**2,(s,t))
    return list(points.items())

def permute(items,parity):
    """Fisher-Yates with the explicit 32-bit xorshift used during construction."""
    data=list(items)
    seed=125409+parity
    for i in range(len(data)-1,0,-1):
        seed=(seed^((seed<<13)&0xffffffff))&0xffffffff
        seed=(seed^(seed>>17))&0xffffffff
        seed=(seed^((seed<<5)&0xffffffff))&0xffffffff
        j=seed%(i+1)
        data[i],data[j]=data[j],data[i]
    return data

def choose(items,divisor,parity,individual):
    # A sector with no exceptional prime uses its complete original grid.
    if individual and divisor==1:
        return [p for _,p in items]
    good=[]
    points=[]
    for value,pair in permute(items,parity):
        product=1
        block=1
        for i,old in enumerate(good,1):
            block*=value-old
            if i%16==0:
                product=product*(block%divisor)%divisor
                block=1
        if gcd(product*(block%divisor)%divisor,divisor)==1:
            good.append(value)
            points.append(pair)
    return points

def main():
    p=ArgumentParser(description=__doc__)
    p.add_argument('receipt',type=Path)
    p.add_argument('output',type=Path)
    args=p.parse_args()
    receipt=json.loads(args.receipt.read_text())
    core=module('weight9_conductor_base','conductor-wildcards.py')
    cases,joint=core.factor_small(9,json.loads((HERE/'trial-hints.json').read_text()))
    bound=receipt['index_bound']
    grids=[grid(parity,bound) for parity in (0,1)]
    hints=list(map(int,receipt['collision_divisors']))
    rows=[]
    files={}
    for row in receipt['cases']:
        parity,m=row['parity'],row['M']
        c=cases[str(m)]
        individual=row['scope']=='individual'
        modulus=int(c['rem']) if individual else joint
        name=f'p{parity}-'+(str(m) if individual else 'global')+'.json'
        if name not in files:
            files[name]=choose(grids[parity],gcd(modulus,hints[parity]),parity,individual)
        n=len(files[name])
        assert n==row['samples'] and c['quota']==row['wildcards']
        rows.append(dict(M=m,parity=parity,scope=row['scope'],samples=n,primes=len(c['ps']),
                         original_quota=c['quota'],wildcards=c['quota'],points=name))
    assert len(rows)==106 and len({(r['M'],r['parity']) for r in rows})==106
    files['manifest.json']=rows
    with zipfile.ZipFile(args.output,'w',compression=zipfile.ZIP_DEFLATED) as z:
        for name,value in sorted(files.items()):
            info=zipfile.ZipInfo(name,(1980,1,1,0,0,0)); info.compress_type=zipfile.ZIP_DEFLATED
            z.writestr(info,json.dumps(value,separators=(',',':'))+'\n')
    print(f'{len(rows)} sectors and {len(files)-1} point lists written to {args.output}')

if __name__=='__main__':
    main()
