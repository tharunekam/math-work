from pathlib import Path
import json
import sys
from math import prod
from flint import ctx
from check_archimedean_9932 import angles_and_period,verify_lattice

rows=json.loads(Path('cheby-archimedean.json').read_text())
ledgers=json.loads(Path('cheby-deep-projections.json').read_text())
for row,record in zip(rows,ledgers,strict=True):
    abc=list(map(int,row['coefficients']))
    assert abc==record['abc'] and len(row['points'])==5
    ctx.prec=4*(max(z['scaleDigits'] for z in row['runs'])+100)
    angles,period=angles_and_period(abc,row['points'])
    assert period*10**12>1
    for z in row['runs']:verify_lattice(z,angles)
    assert record['status']=='completed' and int(record['bound'])==10**1000
    marks=[list(map(int,p)) for p in record['marks']]
    assert len({x for x,y in marks})==4
    assert all(0<x<=10**1000 and prod(1+h*x for h in abc)==y*y for x,y in marks)
    print(abc,'five real logarithms, two lattices and four integral marks verified')
