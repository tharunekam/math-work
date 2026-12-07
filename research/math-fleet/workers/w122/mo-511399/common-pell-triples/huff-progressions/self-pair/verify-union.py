#!/usr/bin/env python3
"""Write exact seeds plus finite-search outputs, externally sort, count their union."""
import argparse
import itertools
import json
from collections import Counter
from math import gcd, isqrt
from pathlib import Path
import subprocess
import tempfile

parser=argparse.ArgumentParser()
parser.add_argument('--output',default='self-union.json')
opt=parser.parse_args()
with tempfile.TemporaryDirectory(dir='.') as temp:
    rows=Path(temp)/'rows'
    with rows.open('w') as fp:
        def emit(a,b,x,y):
            print(a,b,x,y,file=fp)
        with open('self-seeds.txt') as seeds:
            for line in seeds:
                a,b,x,r,s,t=line.split()
                emit(a,b,x,int(r)*int(s)*int(t))
        for name in ['mixed3500.txt','all-kernels.txt']:
            with open(name) as seeds:
                for line in seeds:
                    a,b,*marks=line.split()
                    for mark in marks:
                        x,y=mark.split(':'); emit(a,b,x,y)
        for name in ['self-mixed.json','mixed3500-verdict.json','all-kernels-verdict.json']:
            for record in json.loads(Path(name).read_text())['rich']:
                a,b,_=record['abc']
                for x,y in record['marks']:emit(a,b,x,y)
    ordered=Path(temp)/'sorted'
    subprocess.run(['sort','-u','-T',temp,'-S','32M','-o',str(ordered),str(rows)],check=True,env={'LC_ALL':'C'})
    hist=Counter(); rich=[]; count=0
    with ordered.open() as src:
        for (a,b),group in itertools.groupby((l.split() for l in src),key=lambda r:r[:2]):
            a,b=map(int,(a,b)); assert 0<a<b and gcd(a,b)==1
            marks=[]
            for _,_,x,y in group:
                x,y=map(int,(x,y))
                assert x>0 and y>0 and y*y==(1+a*x)*(1+b*x)*(1+(a+b)*x)
                marks.append((x,y)); count+=1
            assert len(set(x for x,y in marks))==len(marks)
            hist[len(marks)]+=1
            if len(marks)>1:rich.append({'abc':list(map(str,(a,b,a+b))),'marks':[[str(x),str(y)] for x,y in sorted(marks)]})
    result={'models':sum(hist.values()),'marks':count,'hist':dict(sorted(hist.items())),'rich':rich}
    Path(opt.output).write_text(json.dumps(result,separators=(',',':'))+'\n')
    print(result['models'],result['marks'],result['hist'])
