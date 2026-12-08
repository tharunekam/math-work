"""Rebuild a linear-space completion and check each of its twelve color classes."""
import argparse
from collections import Counter
from hashlib import sha256
from itertools import combinations, zip_longest
import json
from pathlib import Path

def verify(rows):
    counts=Counter()
    total=0
    fingerprint=sha256()
    seen=set()
    for index,(large,colors) in enumerate(rows):
        assert tuple(large) not in seen
        seen.add(tuple(large))
        assert all(mask.bit_count()>=3 and 0<mask<1<<12 for mask in large)
        assert all((a&b).bit_count()<=1 for a,b in combinations(large,2))
        support=0
        for b in large: support|=b
        assert support==4095
        lines=sorted(large+[int((1<<i)|(1<<j)) for i,j in combinations(range(13),2)
                            if not any((b>>i&1) and (b>>j&1) for b in large)])
        assert len(colors)==len(lines) and all(0<=c<12 for c in colors)
        classes=[0]*12
        star=0
        for mask,c in zip(lines,colors):
            assert classes[c]&mask==0
            classes[c]|=mask
            if mask>>12&1:
                assert mask==(1<<12)|(1<<c)
                star|=1<<c
        assert star==4095
        total+=len(lines)
        counts[len(large)]+=1
        fingerprint.update(bytes(colors))
    return {'geometries':sum(counts.values()),'lineAssignments':total,
            'largeLineCounts':dict(sorted(counts.items())),
            'minimumColors':12,'maximumColors':12,'colorSHA256':fingerprint.hexdigest()}

def raw(masks,witnesses):
    with Path(masks).open() as a,Path(witnesses).open() as b:
        for i,(x,y) in enumerate(zip_longest(a,b)):
            assert x is not None and y is not None
            row=list(map(int,x.strip().split(',')))
            data=list(map(int,y.split()))
            assert len(data)>2 and data[0]==i and data[1]>0
            yield row,data[2:]

def compact(folder):
    for p in sorted(Path(folder).glob('twelve-*.jsonl')):
        for line in p.read_text().splitlines():
            row,packed=json.loads(line)
            yield row,[int(d,16) for d in packed]

if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('source')
    ap.add_argument('witness_file',nargs='?')
    args=ap.parse_args()
    rows=raw(args.source,args.witness_file) if args.witness_file else compact(args.source)
    print(json.dumps(verify(rows)))
