"""Independently check positive rational translates and the complete abstract searches."""
import argparse
from collections import defaultdict
from fractions import Fraction as F
from hashlib import sha256
import itertools,json,math,subprocess
from pathlib import Path
from asymmetric_report import certificate
from catalog_external_seeds import normalize
from transpose_search import rational_square

def compare_control(binary,directions,triples=False):
    payload=''.join(f'{p.numerator} {p.denominator}\n' for p in sorted(directions))
    raw=subprocess.check_output([str(binary.resolve()),'--abstract','all',*(['--triples'] if triples else [])],input=payload,text=True)
    expected=defaultdict(set);full=set(directions)|{1/p for p in directions}
    for values in itertools.combinations(sorted(full),3 if triples else 4):
        x=values[0]
        if triples or x*values[3]!=values[1]*values[2]:expected[tuple(a/x for a in values[1:])].add(x)
    expected={k:v for k,v in expected.items() if len(v)>=2}
    actual={}
    for line in raw.splitlines():
        kind,*items=line.split()
        if kind=='summary':continue
        q=tuple(map(F,items))
        width=2 if triples else 3
        assert tuple(q[:width]) not in actual;actual[tuple(q[:width])]=set(q[width:])
    assert expected==actual
    return dict(direction_set_size=3 if triples else 4,directions=len(directions),recorded_shapes=len(actual),three_or_more=sum(len(v)>=3 for v in actual.values()),full=sum(len(v)>=4 for v in actual.values()))

def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--binary',type=Path,required=True);p.add_argument('--raw',type=Path,nargs='+',required=True);p.add_argument('--out',type=Path,required=True)
    o=p.parse_args();controls=[]
    # In this synthetic family the 16 products are deliberately arbitrary rationals.
    synthetic={F(i*j) for i in [13,17,19,23] for j in [1,2,5,11]}
    controls.append(compare_control(o.binary,synthetic));assert controls[-1]['full']>0
    finite=set()
    for m in range(2,11):
        for n in range(1+(m%2),m,2):
            if math.gcd(m,n)>1:continue
            z=F(m*m-n*n,2*m*n);finite.add(max(z,1/z))
    controls.append(compare_control(o.binary,finite))
    controls.append(compare_control(o.binary,finite,True));controls.append(compare_control(o.binary,synthetic,True))
    rec=[];shapes=[];natural=[];patterns=set()
    for f in o.raw:
        b=f.read_bytes();tot=None;near=0;orbit=None;orbit_near=[]
        for line in b.decode().splitlines():
            kind,*parts=line.split()
            if kind=='reciprocal':
                vertices,retained,count=map(int,parts);assert count==len(orbit_near)
                orbit=dict(vertices=vertices,retained_edges=retained,near=count);continue
            if kind=='orbit_witness':continue
            if kind in ('near','five') and len(parts) in (3,4):
                v=list(map(F,parts));short=len(v)==3
                if short:v.append(F(1))
                l,r,a,c=v;C=l
                rows=[F(0),*[C/q for q in sorted({l,1/l,r,1/r})]]
                cols=[F(0),*[C*q for q in sorted({a,1/a,c,1/c})]]
                assert all(rational_square(x+y) for x in rows for y in cols)
                if not short:
                    w=certificate(rows,cols);natural.append(w);print('FIVE',json.dumps(w),flush=True)
                else:
                    orbit_near.append(normalize(rows,cols,dict(source='reciprocal Pythagorean domain',campaign=f.name)))
                continue
            if kind=='summary':
                n,edges,rich,symmetric,probes,keys,nn,found=map(int,parts)
                assert edges==n*(n+1)//2 or found
                tot=dict(directions=n,edges=edges,rich_multipliers=rich,symmetric_quartets=symmetric,nonsymmetric_quartets=probes,distinct_shapes=keys,near=nn,full=found)
                continue
            assert kind in ('near','five')
            vals=list(map(F,parts));q=[F(1),*vals[:3]];scales=vals[3:]
            assert len(scales)>=3 and len(scales)==len(set(scales));near+=1
            assert all(rational_square(1+(s*x)**2) for s in scales for x in q)
            cols=[F(0),*[x*x for x in q]];rows=[F(0),*[1/(s*s) for s in scales[:4]]]
            assert all(rational_square(r+c) for c in cols for r in rows)
            if len(rows)==5:
                w=certificate(rows,cols);natural.append(w);print('FIVE',json.dumps(w),flush=True)
            tag=tuple(q),tuple(sorted(scales))
            if tag not in patterns and len(rows)==4:
                shapes.append(normalize(cols,rows,dict(source='multiplicative Pythagorean translates',campaign=f.name,scales=list(map(str,scales)),ratios=list(map(str,q)))))
            patterns.add(tag)
        assert (tot and near==tot['near']) or natural
        shapes.extend(orbit_near);rec.append(dict(file=f.name,sha256=sha256(b).hexdigest(),summary=tot,reciprocal=orbit))
    Path(str(o.out)+'.seeds.json').write_text(json.dumps(shapes,indent=2)+'\n')
    result=dict(controls=controls,campaigns=rec,marked_rational_candidates=len(shapes),natural_witnesses=natural)
    Path(str(o.out)+'.json').write_text(json.dumps(result,indent=2)+'\n');print(result)
if __name__=='__main__':main()
