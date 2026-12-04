#!/usr/bin/env python3
"""Combine the exact slope bound, 64-bit prime-gap search and the low-k certificates."""
import argparse
import hashlib
import json
import math
import subprocess
from collections import Counter
from fractions import Fraction
from pathlib import Path

import center_ratio_bound
from denominator_six_certificate import exp_upper

HERE=Path(__file__).resolve().parent


def bounds():
    c=Fraction(103883,100000)
    ans={}
    for q in (8,9):
        for p in range(q+1,3*q):
            if math.gcd(p,q)==1 and Fraction(p,q)<Fraction(25,9):
                ans[p,q]=math.ceil(Fraction(p+1,2*p)*exp_upper(c*Fraction((p+q)*p,2*(p-1))))
    return ans


def invoke(binary,bound,kmin,C):
    inp=''.join(f'{p} {q} {v}\n' for (p,q),v in C.items())
    s=subprocess.run([binary,str(bound),str(kmin)],input=inp,text=True,capture_output=True,check=True).stdout
    rows={}
    for line in s.splitlines():
        assert not line.startswith('HIT')
        fields=line.split()
        if len(fields)==7:
            p,q,v,count,prime,other,hits=map(int,fields)
            assert v==C[p,q] and count==prime+other and hits==0
            rows[p,q]=count
    assert set(rows)==set(C)
    return s,rows


def direct_prefix(bound,kmin,C):
    rows=Counter()
    for m in range(1,bound):
        for k in range(kmin,m+1):
            if any(all(s%i for i in range(2,math.isqrt(s)+1)) for s in range(m+1,m+k+1)):
                break
            right=math.lcm(*range(m+1,m+k+1))
            for n in range(m-k+1):
                r=Fraction(2*m+k+1,2*n+k+1)
                key=(r.numerator,r.denominator)
                if key not in C or m>=C[key]*k:
                    continue
                assert math.lcm(*range(n+1,n+k+1))!=right
                rows[key]+=1
    return {key:rows[key] for key in C}


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--binary',type=Path,required=True)
    ap.add_argument('--out',type=Path,required=True)
    args=ap.parse_args()
    C=bounds()
    assert max(C.values())==18369554<28313999
    ratio= center_ratio_bound.certify()
    assert ratio==json.loads((HERE/'center-ratio-bound.json').read_text())
    _,small=invoke(args.binary,300,2,C)
    assert small==direct_prefix(300,2,C)
    out,rows=invoke(args.binary,10726905041,101,C)
    frozen=['k5-all-q60.json','k6-22-all-q60.json','k23-25-all-q60.json',
            'k26-100-slopes.json','k26-100-q12-complement.json','q7-all-lengths.json']
    first=[]
    for f in frozen[:3]:
        d=json.loads((HERE/f).read_text())
        assert d['parameters']['qmax']>=9 and not d['parameters']['sample']
        first.extend(r['k'] for r in d['runs'] if not r['solutions'])
    assert first==list(range(5,26))
    for f in frozen[3:5]:
        d=json.loads((HERE/f).read_text())
        assert d['parameters']['qmax']>=9 and [r['k'] for r in d['runs'] if not r['hits']]==list(range(26,101))
    low=[]
    for k in range(2,5):
        Q=math.lcm(*range(1,k+1))//k
        step=1 if k%2 else 2
        h=(k-1)*step//2
        for (p,q),v in C.items():
            if p**k>=Q*q**k or (step==2 and p*q%2==0):
                continue
            dmax=(step*(v*k+1)+h)//p
            for d in range(1,dmax+1):
                if step==2 and d%2==0:
                    continue
                n,m=(d*q-h)//step-1,(d*p-h)//step-1
                if n<0 or m<n+k or m>=v*k:
                    continue
                assert math.lcm(*range(n+1,n+k+1))!=math.lcm(*range(m+1,m+k+1))
            low.append(dict(k=k,p=p,q=q,dmax=dmax))
    files=[Path(__file__),HERE/'rational_slope_gaps_v2.cpp',HERE/'center_ratio_bound.py',
           HERE/'denominator_six_certificate.py',args.binary]
    result=dict(all_passed=True,all_lengths_through_denominator=9,ratio_proof=ratio,
                source_sha256={p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in files},
                dependencies={f:hashlib.sha256((HERE/f).read_bytes()).hexdigest() for f in frozen},
                finite_threshold=10726905041,small_direct_controls=[dict(p=p,q=q,count=n) for (p,q),n in small.items()],
                finite_scan=out,total_candidates=sum(rows.values()),direct_small_lengths=low)
    args.out.write_text(json.dumps(result,indent=2)+'\n')
    print(result['total_candidates'])

if __name__=='__main__':
    main()
