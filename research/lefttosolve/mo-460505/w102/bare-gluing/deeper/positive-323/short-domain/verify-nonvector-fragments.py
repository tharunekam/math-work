"""Replay the 3,481 translated-normal nonvector plane fragments against the bare specimen."""
import argparse
from base64 import b64decode
from collections import Counter
from hashlib import sha256
from importlib.util import spec_from_file_location, module_from_spec
import json
from pathlib import Path
import sys
from zlib import decompress

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
spec = spec_from_file_location('relations', HERE/'verify-bare-plane-relations.py')
relations = module_from_spec(spec)
spec.loader.exec_module(relations)
check = relations.check

def load(path):
    return json.loads(path.read_bytes())

# Two small local digit tables keep the full independent replay under a second.
powers = (1, 3, 9, 27)
sums = [[sum(p*((x//p+y//p)%3) for p in powers) for y in range(81)] for x in range(81)]
neg = [relations.sub(0,x) for x in range(2187)]

def add(x,y):
    return sums[x%81][y%81]+81*sums[x//81][y//81]

def sub(x,y):
    return add(x,neg[y])

def direct(seed,table):
    points=list(seed);known=set(seed)
    for i,x in enumerate(points):
        for y in points[:i]:
            t=table.get(sub(x,y))
            if t is not None:
                z=sub(t,add(x,y))
                if z not in known:
                    known.add(z);points.append(z)
    return known

def rank_lower_bound(points):
    span={0};o=points[0]
    for x in points[1:]:
        d=sub(x,o)
        if d not in span:
            span={add(h,v) for h in span for v in (0,d,neg[d])}
        if len(span)>27:return True
    return False

def translation_class(points):
    return min(tuple(sorted(sub(x,origin) for x in points)) for origin in points)

def checked_rows(corpus, facts, archive):
    check(corpus['sample']==facts['sample']==archive['sample']==323,'Changed rooted specimen')
    relations.verify(corpus,facts)
    table=relations.geometry(corpus['sample_record'])
    blob=decompress(b64decode(archive['data'],validate=True))
    check(sha256(blob).hexdigest()==archive['decoded_sha256'],'Damaged archive')
    rows=json.loads(blob);classes=set();methods=Counter()
    for seed,points,method in rows:
        check(all(0<=x<2187 and type(x) is int for x in points+seed),'Invalid point')
        check(points==sorted(set(points)) and set(seed)<=set(points),'Noncanonical row')
        relations.noncollinear(seed,table)
        if method is None:
            check(set(points)==direct(seed,table),'Failed physical closure');methods['direct']+=1
        else:
            index,shift=method
            check(index in (0,1) and 0<=shift<2187,'Unknown source')
            U=facts['facts'][index]['unconditionally_coplanar_points']
            check(set(points)=={add(x,shift) for x in U},'Wrong translate');methods['merged']+=1
        check(rank_lower_bound(points),'Could lie inside a three-dimensional vector plane')
        cls=translation_class(points)
        check(cls not in classes,'Repeated translation class');classes.add(cls)
    check(len(rows)==archive['mandatory_rows']==3481 and methods=={'direct':3479,'merged':2},'Incomplete collection')
    return rows

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--archive',type=Path,default=HERE/'nonvector-fragments.json')
    p.add_argument('--emit',type=Path,help='Optional location for the checked uncompressed rows')
    a=p.parse_args();rows=checked_rows(load(HERE/'direct-census.json'), load(HERE/'bare-unconditional-merged-planes.json'),load(a.archive))
    if a.emit:a.emit.write_text(json.dumps(rows,separators=(',',':'))+'\n')
    print('Verified 3,481 distinct translation classes of nonvector coplanar fragments: 3,479 direct, 2 conditional plane equalities.')

if __name__=='__main__':main()
