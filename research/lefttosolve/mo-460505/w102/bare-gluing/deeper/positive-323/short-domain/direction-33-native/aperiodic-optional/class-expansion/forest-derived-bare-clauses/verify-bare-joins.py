#!/usr/bin/env python3
"""Independently replay explicit specimen-323 signed joins in seven physical coordinates."""
import argparse
import hashlib
import json
from pathlib import Path

def digits(n):
    assert 0<=n<2187
    return tuple((n//(3**i))%3 for i in range(7))

def label(v):
    return sum((x%3)*3**i for i,x in enumerate(v))

def image(*summands):
    return label(map(sum,zip(*(digits(c) for c in summands))))

def difference(x,y):
    return label(a-b for a,b in zip(digits(x),digits(y)))

def axis(x,y):
    return min(difference(x,y),difference(y,x))

def triangle(table,x,y,z):
    assert len({x,y,z})==3
    t=image(x,y,z)
    for a,b in ((x,y),(y,z),(z,x)):
        k=axis(a,b)
        assert table.setdefault(k,t)==t

def check(catalogue,record):
    signs={1:0}
    for i,j,k in catalogue['specification']:
        points=[]
        for row,inc in ((i,0),(j,0),(k,1)):
            value=0
            for x in catalogue['rows'][row]:
                value=3*value+x
            points.append(3*value+(catalogue['phases'][row]+inc)%3)
        triangle(signs,*points)
    assert len(signs)==109
    before=dict(signs)
    for d,t in record['extra_signed_families']:
        assert d==axis(0,d)
        z=difference(t,d)
        other=[axis(0,d),axis(d,z),axis(z,0)]
        assert min(other)==d and (len(set(other))==1 if t==0 else len(set(other))==3)
        triangle(signs,0,d,z)
    seed=record['initial_triple'];points=list(seed);assert len(set(points))==3
    used=set()
    for x,y,d,t,z in record['trace']:
        assert x in points and y in points and x!=y and z not in points
        assert axis(x,y)==d and signs[d]==t
        assert image(x,y,z)==t
        if d in before:used.add((d,t))
        points.append(z)
    assert len(record['trace'])==25 and len(set(points))==28
    assert points==record['points'] and sorted(used)==sorted(map(tuple,record['original_signed_cells_used']))
    return len(points)

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('specimen',type=Path,help='direction-33-native/fixed-host-quotient.json')
    parser.add_argument('certificate',type=Path,help='JSON array, document with records field, or JSON lines')
    args=parser.parse_args()
    raw=args.certificate.read_bytes();catalogue=json.loads(args.specimen.read_bytes())['catalogue']
    try:
        data=json.loads(raw)
        records=data if isinstance(data,list) else data['records']
    except (json.JSONDecodeError,KeyError):
        records=[json.loads(row) for row in raw.splitlines() if row.strip()]
    assert records
    for record in records:check(catalogue,record)
    print(json.dumps({'records':len(records),'physical_joins':25*len(records),'bytes_sha256':hashlib.sha256(raw).hexdigest()}))
if __name__=='__main__':
    main()
