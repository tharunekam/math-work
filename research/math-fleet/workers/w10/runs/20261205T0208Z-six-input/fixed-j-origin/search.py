"""Enumerate positive primitive models at the seven specified Campbell j-invariants."""
import argparse
from fractions import Fraction
from math import gcd, isqrt, prod
from pathlib import Path
import gzip
import json
import sys

from sympy import divisors

HERE = Path(__file__).resolve().parent
BASE = HERE.parent
sys.path.insert(0, str(BASE / 'signature/prerequisites'))
from follow import search


def root_configs():
    curves = json.loads((BASE / 'literature/campbell-chords/curves.json').read_text())
    assert len(curves) == 8
    groups = {}
    for i, curve in enumerate(curves[:7], start=1):
        w = list(map(Fraction, curve['roots']))
        coeffs = list(map(int, curve['F']))
        assert w == sorted(w) and len(set(w)) == 3
        assert all(sum(c*x**k for k,c in enumerate(coeffs))==0 for x in w)
        r = (w[1]-w[0])/(w[2]-w[0])
        for f in {r,1-r}:
            groups.setdefault(f, []).append(i)
    return groups


def models(B,C,H):
    for a in range(1,H+1):
        for d in divisors(B*C*a*a):
            if d >= B*a:
                break
            b,rem = divmod(C*a-d, C-B)
            if rem:
                continue
            c,rem = divmod(B*a*b,d)
            if rem or gcd(gcd(a,b),c)!=1:
                continue
            O = Fraction(B*b,b-a)
            assert 0<a<b<c and O>C
            assert a*O==b*(O-B)==c*(O-C)
            yield (a,b,c),O


def previous():
    old={}
    def put(abc, bound, marks, origin):
        k=tuple(sorted(map(int,abc)))
        if k not in old or old[k][0]<bound:
            old[k]=(bound,[int(x[0] if isinstance(x,list) else x) for x in marks],origin)
    for path in [
            BASE/'signature/coeff-24000-anchors-12/pell-100.jsonl.gz',
            BASE/'regular/pell.jsonl.gz', BASE/'inverse/large-pell.jsonl.gz',
            BASE/'incidence/pell.json', BASE/'published/table.json',
            BASE/'literature/branch-replacement/transposed-through-1e150.jsonl']:
        if path.suffix=='.json':
            items=json.loads(path.read_bytes())
            if isinstance(items,dict):
                continue
        else:
            with (gzip.open if path.suffix=='.gz' else open)(path,'rt') as stream:
                items=[json.loads(l) for l in stream]
        for row in items:
            if isinstance(row,dict) and row.get('status','completed')=='completed' and 'bound' in row:
                put(row.get('abc',row.get('A')),int(row['bound']),row['marks'],str(path.relative_to(BASE)))
    return old


def run(H, min_a, bound, budget, output, selected):
    old=previous()
    with gzip.open(output,'wt',compresslevel=5) as f:
        for r,indexes in sorted(root_configs().items()):
            B,C=r.as_integer_ratio()
            for abc,O in models(B,C,H):
                if abc[0]<min_a or selected is not None and abc not in selected:
                    continue
                prior=old.get(abc)
                data=dict(abc=abc,ratio=str(r),O=str(O),sources=indexes)
                if prior and prior[0]>=bound:
                    marks=sorted(x for x in prior[1] if 1<=x<=bound)
                    data.update(status='inherited',prior=prior[2])
                else:
                    if prior: data['prior_shorter']=prior[2]
                    row=search(abc,bound,budget)
                    data.update({k:row[k] for k in ('status','estimatedStreams','classes','base')})
                    if row['status']!='completed':
                        print(json.dumps(data,separators=(',',':')),file=f)
                        continue
                    marks=[x for x,y in row['marks']]
                    data['norms']=row['norms']
                ordinates=[]
                for x in marks:
                    z=prod(1+a*x for a in abc); y=isqrt(z)
                    assert y*y==z
                    ordinates.append([x,y])
                data['marks']=ordinates
                if len(marks)>=5: print(abc,marks,flush=True)
                print(json.dumps(data,separators=(',',':')),file=f)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('H',type=int)
    p.add_argument('min_a',type=int)
    p.add_argument('exp',type=int)
    p.add_argument('budget',type=int)
    p.add_argument('output')
    p.add_argument('--selected',type=Path)
    a=p.parse_args()
    selected=None if a.selected is None else {tuple(map(int,line.split()[:3])) for line in a.selected.read_text().splitlines()}
    run(a.H,a.min_a,10**a.exp,a.budget,a.output,selected)
