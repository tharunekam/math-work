"""Reproduce positive-chart projections using the original Python Pell solver.

From this directory, run python replay_positive_charts.py five [shard] or
python replay_positive_charts.py four [shard]. There are 16 disjoint shards.
The program generates charts with Node, removes earlier families as indicated,
computes all generalized Pell congruence streams, and verifies every ordinate.
"""
import argparse
import gzip
import json
import subprocess
import sys
from itertools import product
from math import gcd, isqrt, prod
from pathlib import Path

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"two-common-square-heights"))
from pell_fibers import factors, records, squarefree_choices
from sympy import divisors, sqrt_mod

def read_charts(mode):
    program=r"""
const fs=require('node:fs'), c=require('./positive_chart_base.cjs');
const get=name=>JSON.parse(fs.readFileSync(name,'utf8'));
const f=c.originalCharts(get('models.json'),70,900,40);
const mode=process.argv[1];
let rows=f;
if(mode==='four'){
  const old=new Set(f.map(x=>x[0]));
  rows=c.originalCharts(get('fourmarks-projective-three-src.json'),45,900,28).filter(x=>!old.has(x[0]));
}
process.stdout.write(JSON.stringify(rows));
"""
    rows=json.loads(subprocess.check_output(["node","-e",program,mode],cwd=HERE))
    if mode=="five":
        assert len(rows)==10568
        return rows
    assert len(rows)==20816
    ledger=HERE.parent/'prescribed-inputs'/'wide-complete.jsonl.gz'
    with gzip.open(ledger,'rt') as f:
        covered={",".join(map(str,json.loads(line)["abc"])) for line in f}
    assert len(covered)==16032
    out=[r for r in rows if r[0] not in covered]
    assert len(out)==20647
    return out

def sieve(rows,height):
    program=r"""
const fs=require('node:fs'),c=require('./positive_chart_base.cjs');
console.log(JSON.stringify(c.sieveRecords(JSON.parse(fs.readFileSync(0,'utf8')),Number(process.argv[1]))))
"""
    out=json.loads(subprocess.check_output(["node","-e",program,str(height)],
                                             input=json.dumps(rows).encode(),cwd=HERE))
    return out['checks'],dict(out['out'])

def base_options(abc):
    for i,c in enumerate(abc):
        a,b=[v for j,v in enumerate(abc) if i!=j]
        fs=factors(b-a)
        support=set(factors(abs(a-c)))|set(factors(abs(b-c)))
        ds=squarefree_choices(support)
        for p in factors(c):
            ds=[d for d in ds if (d%2==1 if p==2 else pow(d,(p-1)//2,p)==1)]
        for m in (64,27,25,49,121,169):
            residues={}
            for d in {z%m for z in ds}:
                squares={d*i*i%m for i in range(m)}
                residues[d]=any((1+c*x)%m in squares and (1+a*x)*(1+b*x)%m in squares for x in range(m))
            ds=[d for d in ds if residues[d%m]]
        # Roots of D modulo t^2 determine the number of independent streams.
        streams=sum(len(sqrt_mod(a*b*d,int(t)**2,all_roots=True)) for d,t in product(ds,divisors(b-a)))
        yield streams,(a,b,c),ds,fs

def projection(abc,anchors,digits):
    streams,(a,b,c),classes,fs=min(base_options(abc),key=lambda row:row[0])
    bound=10**digits
    marks={}
    count=0
    for d in classes:
        for U,V in records(a*b*d,b-a,fs,2*a*b*bound+a+b):
            count+=1
            x,r=divmod(U-a-b,2*a*b)
            if r or not 0<x<=bound: continue
            f,rem=divmod(1+c*x,d)
            if rem or isqrt(f)**2!=f: continue
            z=prod(1+n*x for n in abc)
            y=isqrt(z)
            assert y*y==z
            marks[x]=y
    assert all(int(x) in marks for x in anchors if int(x)<=bound)
    return [",".join(map(str,abc)),digits,[str(a),str(b),str(c)],len(classes),streams,count,
            [[str(x),str(y)] for x,y in sorted(marks.items())]]

def main():
    p=argparse.ArgumentParser()
    p.add_argument("mode",choices=["four","five"])
    p.add_argument("shard",nargs="?",type=int,choices=range(16))
    args=p.parse_args()
    rows=sorted(read_charts(args.mode))
    if args.shard is not None: rows=rows[args.shard::16]
    _, screen=sieve(rows,12000 if args.mode=="five" else 16000)
    for key,marks in rows:
        if args.mode=="five":
            exponent=250 if key in screen else 120
        else:
            exponent=350 if key in screen else 100
        receipt=projection(tuple(map(int,key.split(","))),screen.get(key,marks),exponent)
        print(json.dumps(receipt,separators=(",",":")),flush=True)
if __name__=="__main__":
    main()
