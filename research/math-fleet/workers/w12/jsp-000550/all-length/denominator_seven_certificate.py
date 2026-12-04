#!/usr/bin/env python3
"""Check q=7 interval constants, exact segmented result and finite-height dependencies."""
import argparse
import hashlib
import json
import math
import subprocess
from collections import Counter
from fractions import Fraction
from pathlib import Path

from denominator_six_certificate import exp_upper

HERE=Path(__file__).resolve().parent


def ratio_bounds():
    c=Fraction(103883,100000)
    return {p:math.ceil(Fraction(p+1,2*p)*exp_upper(c*Fraction((p+7)*p,2*(p-1))))
            for p in range(8,21) if math.gcd(p,7)==1 and Fraction(p,7)<exp_upper(c)}


def invoke(binary,bound,kmin,ratios):
    inp=''.join(f'{p} {C}\n' for p,C in ratios.items())
    out=subprocess.run([binary,str(bound),str(kmin)],input=inp,text=True,capture_output=True,check=True).stdout
    counts={}
    for line in out.splitlines():
        assert not line.startswith('HIT')
        fields=line.split()
        if len(fields)==6:
            p,C,pairs,prime,power,hits=map(int,fields)
            assert C==ratios[p] and hits==0 and pairs==prime+power
            counts[p]=pairs
    assert set(counts)==set(ratios)
    return out,counts


def direct_prefix(bound,kmin,C):
    counts=Counter()
    for m in range(1,bound):
        for k in range(kmin,m+1):
            if any(all(v%i for i in range(2,math.isqrt(v)+1)) for v in range(m+1,m+k+1)):
                break
            right=math.lcm(*range(m+1,m+k+1))
            for n in range(m-k+1):
                r=Fraction(2*m+k+1,2*n+k+1)
                if r.denominator!=7 or r.numerator not in C or m>=C[r.numerator]*k:
                    continue
                assert right!=math.lcm(*range(n+1,n+k+1))
                counts[r.numerator]+=1
    return {p:counts[p] for p in C}


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--binary',type=Path,required=True)
    ap.add_argument('--out',type=Path,required=True)
    args=ap.parse_args()
    C=ratio_bounds()
    limit=468991632
    assert max(C.values())==816844
    assert exp_upper(Fraction(18))<limit
    assert 5000*18**2>max(C.values())
    _,sample=invoke(args.binary,300,2,C)
    assert sample==direct_prefix(300,2,C)
    out,counts=invoke(args.binary,limit,101,C)
    frozen=['k5-all-q60.json','k6-22-all-q60.json','k23-25-all-q60.json',
            'k26-100-slopes.json','k26-100-q12-complement.json','q6-all-lengths.json']
    first=[]
    for f in frozen[:3]:
        data=json.loads((HERE/f).read_text())
        assert data['parameters']['qmax']>=7 and data['parameters']['sample']==0
        first.extend(r['k'] for r in data['runs'] if not r['solutions'])
    assert first==list(range(5,26))
    for f in frozen[3:5]:
        data=json.loads((HERE/f).read_text())
        assert data['parameters']['qmax']>=7
        assert [r['k'] for r in data['runs'] if not r['hits']]==list(range(26,101))
    # Lengths 2,3,4 at q=7 (without using any external small-length theorem).
    low=[]
    for k in range(2,5):
        Q=math.lcm(*range(1,k+1))//k
        for p in C:
            if p**k>=Q*7**k:
                continue
            step=1 if k%2 else 2
            if step==2 and p%2==0:
                continue
            h=(k-1)*step//2
            dmax=(step*(C[p]*k+1)+h)//p
            for d in range(1,dmax+1):
                if step==2 and d%2==0 or (d*7-h)%step or (d*p-h)%step:
                    continue
                n,m=(d*7-h)//step-1,(d*p-h)//step-1
                if n<0 or m<n+k or m>=C[p]*k:
                    continue
                assert math.lcm(*range(n+1,n+k+1))!=math.lcm(*range(m+1,m+k+1))
            low.append(dict(k=k,p=p,dmax=dmax))
    sources=[Path(__file__),HERE/'denominator_seven_gaps.cpp',HERE/'denominator_six_certificate.py',args.binary]
    report=dict(all_passed=True,threshold=limit,kmin_gap_check=101,bounds=C,
                independent_direct_prefix_counts=sample,full_gap_output=out,total_gap_pairs=sum(counts.values()),
                direct_small_lengths=low,finite_height_receipt_hashes={f:hashlib.sha256((HERE/f).read_bytes()).hexdigest() for f in frozen},
                source_sha256={p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in sources})
    args.out.write_text(json.dumps(report,indent=2)+'\n')
    print(report['total_gap_pairs'])

if __name__=='__main__':
    main()
