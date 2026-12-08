"""Pack exact five-column receipts, verifying each input and returned offset."""
import argparse
import gzip
import hashlib
import json
from fractions import Fraction as F
from pathlib import Path
from cycle_ratios import qroot,orderings
from five_column_campaign import schedules

def collect(path,seeds,k):
    raw=seeds.read_bytes()
    sha=hashlib.sha256(raw).hexdigest(); tables=json.loads(raw)
    records=sorted((json.loads(f.read_bytes()) for f in path.glob('*.json')),key=lambda r:r['table'])
    assert len({r['table'] for r in records})==len(records)
    covers,_,_=schedules(k);orders=list(orderings(5))
    for r in records:
        i=r['table']
        assert r['seeds_sha256']==sha and r['support_limit']==k
        assert any((m&r['schedule_mask'])==m for m in covers)
        assert sum(1<<orders.index(tuple(p['order'])) for p in r['plans'])==r['schedule_mask']
        assert sum(p['primitive_unsigned_ratios'] for p in r['plans'])==r['total_primitive_unsigned_ratios']
        assert sum(p['signed_square_survivors'] for p in r['plans'])==r['total_signed_square_survivors']
        a,c,_=tables[i-1]
        old={F(v)**2-c[0]**2 for v in a};assert len(old)==r['known_rows']==4
        for v in old:assert all(qroot(v+b*b) is not None for b in c)
        for n,d,indices in r['additional_rows']:
            t=F(n,d);assert t not in old and [j for j,b in enumerate(c) if qroot(t+b*b) is not None]==indices
    summary={'grids':len(records),'seed_sha256':sha,'support_limit':k,
             'unsigned_ratios':sum(r['total_primitive_unsigned_ratios'] for r in records),
             'incremental_unsigned_ratios':sum(r.get('incremental_unsigned_ratios',r['total_primitive_unsigned_ratios']) for r in records),
             'signed_square_survivors':sum(r['total_signed_square_survivors'] for r in records),
             'known_rows':sum(r['known_rows'] for r in records),
             'additional_four':sum(len(v[2])==4 for r in records for v in r['additional_rows']),
             'additional_five':[[r['table'],v] for r in records for v in r['additional_rows'] if len(v[2])==5]}
    return {'summary':summary,'receipts':records}

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('directory',type=Path);p.add_argument('seeds',type=Path);p.add_argument('level',type=int);p.add_argument('output',type=Path)
    args=p.parse_args();packet=collect(args.directory,args.seeds,args.level)
    raw=json.dumps(packet,separators=(',',':')).encode()+b'\n'
    args.output.write_bytes(gzip.compress(raw,mtime=0));assert gzip.decompress(args.output.read_bytes())==raw
    print(packet['summary'])
