#!/usr/bin/env python3
"""Exact rational constants, independent small-box check, and full finite certificate for q<=6."""
import argparse
import hashlib
import json
import math
import subprocess
from collections import Counter
from fractions import Fraction
from pathlib import Path


def exp_upper(x):
    # All terms are positive and, after degree 80, consecutive ratios are at most x/82.
    assert 0<x<82
    term=total=Fraction(1)
    for j in range(1,81):
        term*=x/j
        total+=term
    return total + term*x/81/(1-x/82)


def read_box(binary,bound,qmax):
    s=subprocess.run([binary,str(bound),str(qmax)],text=True,capture_output=True,check=True).stdout
    rows={}
    for line in s.splitlines():
        assert not line.startswith('HIT')
        cols=line.split()
        if len(cols)==5:
            q,total,right,left,hits=map(int,cols)
            assert hits==0 and right+left==total
            rows[q]={'candidate_pairs':total,'right_does_not_divide_left':right,'left_does_not_divide_right':left}
    assert set(rows)==set(range(1,qmax+1))
    return s,rows


def small_direct(bound,qmax):
    counts=Counter()
    prime=[v for v in range(2,2*bound) if all(v%d for d in range(2,math.isqrt(v)+1))]
    for m in range(1,bound):
        for k in range(1,m+1):
            if any(m<s<=m+k for s in prime):
                continue
            right=math.lcm(*range(m+1,m+k+1))
            for n in range(m-k+1):
                r=Fraction(2*m+k+1,2*n+k+1)
                if r>=3 or r.denominator>qmax:
                    continue
                left=math.lcm(*range(n+1,n+k+1))
                assert right!=left
                counts[r.denominator,'total']+=1
                category='right' if left%right else 'left'
                counts[r.denominator,category]+=1
    return {q:dict(candidate_pairs=counts[q,'total'],right_does_not_divide_left=counts[q,'right'],
                   left_does_not_divide_right=counts[q,'left']) for q in range(1,qmax+1)}


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--binary',type=Path,required=True)
    ap.add_argument('--out',type=Path,required=True)
    args=ap.parse_args()
    qmax=6
    bound=2898242
    c=Fraction(103883,100000)
    eu=exp_upper(c)
    assert eu<Fraction(17,6)<3
    bounds=[]
    for q in range(1,qmax+1):
        for p in range(q+1,3*q):
            if math.gcd(p,q)>1 or Fraction(p,q)>=eu:
                continue
            upper=Fraction(p+1,2*p)*exp_upper(c*Fraction((p+q)*p,2*(p-1)))
            assert upper<24000
            bounds.append(dict(p=p,q=q,strict_integer_bound_for_m_over_k=math.ceil(upper)))
    assert exp_upper(Fraction(74,5))<bound
    L=111*Fraction(74,5)**2
    assert L>24000
    assert 1+Fraction(bound+1)/L<Fraction(bound,24000)
    smallbound=200
    _,small=read_box(args.binary,smallbound,qmax)
    assert small==small_direct(smallbound,qmax)
    output,rows=read_box(args.binary,bound,qmax)
    sources=[Path(__file__),Path(__file__).parent/'small_denominator_box.cpp',args.binary]
    report=dict(all_passed=True,source_sha256={p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in sources},
                scope='All k,n,m with m>=n+k and reduced center denominator<=6, subject to the published prime estimates and coefficient lemma.',
                analytic_constant_checks=bounds,small_direct_original_lcm_comparison=dict(bound=smallbound,rows=small),
                full_box_output=output,full_box_counts=rows,total_finite_pairs=sum(r['candidate_pairs'] for r in rows.values()))
    args.out.write_text(json.dumps(report,indent=2)+'\n')
    print(report['total_finite_pairs'],max(r['strict_integer_bound_for_m_over_k'] for r in bounds))
if __name__=='__main__':
    main()
