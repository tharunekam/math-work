"""Deduplicate the lexicographically ordered groups with verification of raw word digests."""
import argparse
import gzip
import hashlib
import json
from pathlib import Path
import subprocess

ROOT=Path(__file__).resolve().parent

def normalize(n,records,names,outname):
    assert len(records)==len(names)
    total=0
    with open(ROOT/outname,'wb') as dest:
        proc=subprocess.Popen([str(ROOT/'unique'),str(n)],stdin=subprocess.PIPE,stdout=dest,stderr=subprocess.PIPE)
        for r,name in zip(records,names,strict=True):
            raw=gzip.decompress((ROOT/name).read_bytes())
            assert hashlib.sha256(raw).hexdigest()==r.get('sha256',r.get('raw_sha256')) and raw.count(b'\n')==r['links']
            proc.stdin.write(raw)
            total+=r['links']
        proc.stdin.close()
        stderr=proc.stderr.read().decode().strip()
        assert proc.wait()==0
    data=(ROOT/outname).read_bytes()
    rows=data.count(b'\n')
    assert stderr.startswith(f'words={total} types={rows} ')
    return dict(raw_words=total,classes=rows,sha256=hashlib.sha256(data).hexdigest(),details=stderr)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('which',choices=['219','273via220','272via220','273via219','272via219']); a=p.parse_args()
    if a.which=='219':
        records=[json.loads(l) for l in (ROOT/'ord219.jsonl').read_text().splitlines()]
        assert [i for r in records for i in range(r['start'],r['start']+r['count'])]==list(range(13715))
        names=[f"ord219/{r['start']:05}.txt.gz" for r in records]
        result=normalize(14,records,names,'ordinary219.txt')
    else:
        edge,via=map(int,a.which.split('via'))
        if via==220:
            records=[json.loads(l) for l in (ROOT/'children220.jsonl').read_text().splitlines()]
            records=[r for r in records if r['e']==edge]
            assert [r['i'] for r in records]==list(range(286))
            names=[f"e{edge}from220/{r['i']:03}.gz" for r in records]
        else:
            records=[json.loads(l) for l in (ROOT/f'{edge}via219.jsonl').read_text().splitlines()]
            words=(ROOT/'ordinary219.txt').read_text().splitlines()
            assert [i for r in records for i in range(r['a'],r['a']+r['count'])]==list(range(len(words)))
            names=[f"e{edge}from219/{r['a']:07}.gz" for r in records]
        result=normalize(15,records,names,a.which+'.txt')
    print(json.dumps(result,indent=2))
