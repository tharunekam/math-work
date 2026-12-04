"""Recompute and certify the unordered-triple partition field, units, and S-class group."""
import argparse
import ast
import hashlib
import json
import re
import subprocess
from pathlib import Path

from resolvent import construct

HERE=Path(__file__).resolve().parent


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--gp',default='gp')
    gp=ap.parse_args().gp
    f=HERE/'field.gp'
    u=HERE/'units.gp'
    c=HERE/'cert.gp'
    base=construct()
    assert json.loads((HERE/'resolvent.json').read_text())['resolvent_descending']==base
    r=ast.literal_eval(re.search(r'^R=Pol\((\[[\d,\-]+\])\);',f.read_text(),re.M).group(1))
    assert r==base
    run=subprocess.run([gp,'-fq','-s','600M',str(f),str(u),str(c)],capture_output=True,text=True,check=True)
    assert not run.stderr,run.stderr
    field_text=(HERE/'field.txt').read_text()
    unit_text=(HERE/'units.txt').read_text()
    cert_text=(HERE/'cert.txt').read_text()
    assert unit_text.startswith(field_text) and cert_text.startswith(field_text)
    assert run.stdout==unit_text+cert_text.removeprefix(field_text)
    rows=run.stdout.splitlines()
    get=lambda key:next(r.removeprefix(key) for r in rows if r.startswith(key))
    ideals=ast.literal_eval(get('S PLACES '))
    gen=ast.literal_eval(get('FUNDAMENTAL UNIT CANDIDATES '))
    assert len(gen)==6 and all(d>0 and len(co)==10 for d,co in gen)
    rels=[ast.literal_eval(r.removeprefix('S PRIME ')) for r in rows if r.startswith('S PRIME ')]
    assert len(rels)==13 and all(j==i+1 and p==ideals[i][0] for i,(j,p,_,_) in enumerate(rels))
    assert sum(e*f0 for p,e,f0 in ideals if p==2)==10
    assert all(sum(e*f0 for q,e,f0 in ideals if q==p)==10 for p in [2,3,5,509])
    assert {t[2][0] for t in rels}=={0,1}
    disc=int(get('DISCRIMINANT '))
    pair=10739674329760000000000000000
    natural=-407200000
    assert disc*natural==pair
    assert get('SIGNATURE ')=='[4, 3]' and get('TORSION ')=='[2, -1]'
    assert get('PROVISIONAL CLASS ')=='[2]' and get('PROVISIONAL S CLASS ')=='1'
    assert get('CLASS ONLY CERTIFIED ')=='1' and get('FULL BNF CERTIFIED ')=='1'
    inputs=[Path(__file__),HERE/'resolvent.py',HERE/'resolvent.json',f,u,c,HERE/'field.txt',HERE/'units.txt',HERE/'cert.txt']
    print(json.dumps({'source_sha256':{p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in inputs},
       'defining_polynomial':get('REDUCED '),'discriminant':disc,'signature':[4,3],'class_number':2,'S_class_number':1,
       'S_prime_class_vectors':[w[2] for w in rels],'S_prime_ramification_inertia':ideals,
       'fundamental_units':gen,'torsion_order':2,'regulator_approximation':get('REGULATOR APPROX '),
       'S_squareclass_dimension':4+3+len(ideals),'class_only_certification':1,'full_certification':1},indent=2))


if __name__=='__main__':
    main()
