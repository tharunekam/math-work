"""Rebuild compact ledgers and numeric receipt. Refuse any missing source or unchecked seed."""
import collections
import gzip
import hashlib
import json
from math import prod
from pathlib import Path

here=Path(__file__).resolve().parent
def gz(path,data):
    path.write_bytes(gzip.compress(data,mtime=0))
def compact(a):
    return json.dumps(a,separators=(',',':')).encode()
def sha(data):
    return hashlib.sha256(data).hexdigest()

def main():
    source=json.load(gzip.open(here/'upper-rank2.json.gz','rt'))
    ids={m['id'] for m in source}
    assert len(ids)==len(source)==5085
    report={'source_pin':'6fedd3ab463a70e52061ebc0b04832ad19fd2e01','source_shards':40,
            'models':len(source),'model_data_sha256':sha(compact(source)),
            'torsion':dict(collections.Counter(str(x['torsion']) for x in source))}
    total={}
    for mode in ('r5-n2','r2-n1'):
        stats=collections.Counter()
        byabc={}
        checked=set()
        largest=0
        raw=[]
        shards=sorted(here.glob(mode+'-allgens.*.jsonl.gz'))
        assert len(shards)==40
        for f in shards:
            for line in gzip.open(f,'rb'):
                obj=json.loads(line)
                assert obj['id'] in ids and obj['id'] not in checked
                checked.add(obj['id'])
                row=obj['stats'].copy()
                largest=max(largest,row.pop('largest_origin_loop',0))
                stats.update(row)
                raw.append(line)
                for abc,xys in obj['models']:
                    abc=tuple(abc)
                    for x,y in xys:
                        assert x>0 and y>0 and y*y==prod(1+a*x for a in abc)
                        assert byabc.setdefault(abc,{}).setdefault(x,y)==y
                        assert total.setdefault(abc,{}).setdefault(x,y)==y
        assert ids==checked
        data=b''.join(raw)
        gz(here/(mode+'-models.jsonl.gz'),data)
        report[mode]={'stats':stats,'largest_origin_quotient':largest,'source_models':len(ids),
                      'normalized_triples':len(byabc),'mark_histogram':dict(collections.Counter(map(len,byabc.values()))),
                      'uncompressed_jsonl_sha256':sha(data)}
    raw=(here/'projections-300.jsonl').read_bytes().splitlines()
    rows=sorted(map(json.loads,raw),key=lambda r:r['abc'])
    assert {tuple(r['abc']) for r in rows}==set(total) and len(rows)==len(total)
    for r in rows:
        assert r['status']=='completed' and int(r['bound'])==10**300
        abc=tuple(r['abc']); marks=dict(r['marks'])
        assert all(marks[x]==y for x,y in total[abc].items() if x<=10**300)
        assert all(0<x<=10**300 and 0<y and prod(1+a*x for a in abc)==y*y for x,y in marks.items())
    ds=b''.join(compact(r)+b'\n' for r in rows)
    gz(here/'all-projections.jsonl.gz',ds)
    report['projection']={'bound':'10^300','models':len(rows),'completed':len(rows),'ranges_skipped':0,
                          'mark_histogram':dict(collections.Counter(len(r['marks']) for r in rows)),
                          'norm_records':sum(r['norms'] for r in rows),'uncompressed_jsonl_sha256':sha(ds),
                          'strongest':[(r['abc'],r['marks']) for r in rows if len(r['marks'])>=4]}
    (here/'receipt.json').write_text(json.dumps(report,indent=2,sort_keys=True)+'\n')
if __name__=='__main__':main()
