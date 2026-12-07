"""Emit the original named orbits with exact field arithmetic, cross-checking the linked model."""
from fractions import Fraction as F
from pathlib import Path
import json
import re
import xml.etree.ElementTree as ET

BASE = Path(__file__).resolve().parent
ZERO = (F(0), F(0))
ONE = (F(1), F(0))

def pair(raw):
    return tuple(F(item) for item in raw)

def add(v, w):
    return v[0] + w[0], v[1] + w[1]

def neg(v):
    return -v[0], -v[1]

def mul(v, w):
    a,b=v;c,d=w
    return a*c+b*d, a*d+b*c+b*d

def div(v, w):
    a,b=w
    denominator=a*a+a*b-b*b
    return mul(v, ((a+b)/denominator, -b/denominator))

def direction(v):
    first=next(x for x in v if x!=ZERO)
    return tuple(div(x,first) for x in v)

def transform(M,v):
    return tuple(add(add(mul(row[0],v[0]), mul(row[1],v[1])), mul(row[2],v[2])) for row in M)

def json_vec(v):
    return [[str(x),str(y)] for x,y in v]

source=ET.parse(BASE.parent/'source-original.vZome')
names={x.get('name') for x in source.iter('Direction') if 'prototype' not in x.attrib}
# The original is unprefixed beneath its namespace-qualified root.
assert len(names)==19
bundle=json.loads((BASE/'golden-icosahedral-symmetry.json').read_text())
matrices=[[[pair(x) for x in row] for row in M] for M in bundle['symmetry']['matrices']]
lookup={}
rows=[]
for orbit in bundle['orbits']:
    name=orbit['name']
    if name not in names: continue
    v=[pair(x) for x in orbit['prototype']]
    unit=pair(orbit['unitLength'])
    axes={}
    for M in matrices:
        vector=transform(M,v); key=direction(vector)
        axes.setdefault(key,vector)
        if key in lookup: assert lookup[key][0]==name
        lookup[key]=(name,vector,unit)
    rows.append({'name':name,'prototype':orbit['prototype'],'unitLength':orbit['unitLength'],'axisCount':len(axes),'axes':[json_vec(a) for a in axes.values()]})
paired={}
for node in source.iter('Direction'):
    p=node.get('prototype');
    if not p: continue
    f=p.split(); v=[pair(f[i:i+2]) for i in range(0,6,2)]
    for M in matrices:paired[direction(transform(M,v))]=node.get('name')
counts={}
seen={}
model=BASE.parent/'reconstruct/original.tsv'
if model.exists():
    def readpoint(s):
        return [pair(x.split(',')[::-1]) for x in re.findall(r'\(([^)]*)\)',s)]
    for line in model.read_text().splitlines():
        if not line.startswith('E\t'):continue
        _,s,t=line.split('\t');d=[add(x,neg(y)) for x,y in zip(readpoint(t),readpoint(s))]; key=direction(d)
        if key in lookup:
            name,proto,unit=lookup[key];i=next(i for i,q in enumerate(proto) if q!=ZERO);ratio=div(d[i],mul(proto[i],unit));ratios=seen.setdefault(name,{});ratios[str(tuple(map(str,ratio)))]=ratios.get(str(tuple(map(str,ratio))),0)+1
        else:name='file prototype '+paired[key] if key in paired else 'unmatched'
        counts[name]=counts.get(name,0)+1
out={'sourceNameCount':len(names),'unorientedAxisCount':len(lookup),'disjointOrbitCounts':{r['name']:r['axisCount'] for r in rows},'coefficientConvention':'[a,b] denotes a+b*phi. Each returned axis representative also permits its negative; rotation matrices in the source JSON.','originalRenderedEdgeCountByFamily':counts,'originalSignedScalarFactorsRelativeToPrototypeTimesUnit':seen,'orbits':rows}
(BASE/'2011-named-directions.json').write_text(json.dumps(out,indent=1)+'\n');print(out['unorientedAxisCount'],out['disjointOrbitCounts'],counts);print(seen)
