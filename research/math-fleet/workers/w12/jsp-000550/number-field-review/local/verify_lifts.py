#!/usr/bin/env python3
"""Verify each control's field square identity in the rational power basis."""
import argparse
import ast
import hashlib
import json
import subprocess
from fractions import Fraction
from pathlib import Path


FIELD=[14,-12,54,-6,-6,0,1]
ONE=[Fraction(1)]+[Fraction(0)]*5


def powerbasis(encoded):
    d,nums=encoded
    assert d>0 and len(nums)==6
    return [Fraction(a,d) for a in nums]


def multiply(a,b):
    c=[Fraction(0)]*11
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j]+=x*y
    for k in range(10,5,-1):
        for j in range(6):
            c[k-6+j]-=c[k]*FIELD[j]
    return c[:6]


def verify(data):
    units=[powerbasis(u) for u in data['field_basis']]
    aq,bq=map(powerbasis,data['quadratic_coefficients'])
    for p,q,mask,root in data['control_roots']:
        delta=ONE
        for i,u in enumerate(units):
            if mask>>i&1:delta=multiply(delta,u)
        r=powerbasis(root)
        actual=multiply(multiply(r,r),delta)
        v=27*p
        expected=[x*v*v+y*v*q+z*q*q for x,y,z in zip(ONE,aq,bq)]
        assert expected==actual,(p,q,mask)


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--gp')
    ap.add_argument('--receipt')
    args=ap.parse_args()
    here=Path(__file__).resolve().parent
    field=here.parents[1]/'general'/'norm43_field.gp'
    gp=here/'review_lifts.gp'
    if args.gp:
        run=subprocess.run([args.gp,'-fq','-s','250000000'],input=field.read_text()+'\n'+gp.read_text(),
                           text=True,stdout=subprocess.PIPE,stderr=subprocess.PIPE,check=True)
        if run.stderr:raise RuntimeError(run.stderr)
        records={}
        for line in run.stdout.splitlines():
            tag=line.split()[0]
            if tag in ('FORMS','BASIS','LIFT'):
                records.setdefault(tag,[]).append(ast.literal_eval(line[len(tag)+1:]))
        data=dict(field_basis=records['BASIS'][0],quadratic_coefficients=records['FORMS'][0],
                  control_roots=records['LIFT'],input_sha256={p.name:hashlib.sha256(p.read_bytes()).hexdigest()
                                                            for p in (field,gp,Path(__file__))})
    else:
        data=json.loads(Path(args.receipt).read_text())
    verify(data)
    assert len(data['control_roots'])==14
    if args.gp:print(json.dumps(data,indent=2))
    else:print('14 field square identities verified')


if __name__=='__main__':
    main()
