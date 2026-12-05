"""Resume a wide projection using the complete rows available in a gzip stream."""
from pathlib import Path
import gzip,json,sys,zlib
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from math import isqrt,prod
directory=Path(__file__).resolve().parent
sys.path.insert(0,str(next(d for d in [directory.parent/'square-ratio',directory.parent/'squarepair'] if d.exists())))
from project import project

def load_rows(path):
    if not path.exists():return []
    raw=zlib.decompressobj(16+zlib.MAX_WBITS).decompress(path.read_bytes())
    return [json.loads(s) for s in raw[:raw.rfind(b'\n')].splitlines()]
def write(path,raw):
    t=path.with_suffix('.tmp')
    t.write_bytes(raw)
    t.replace(path)

def run():
    seeds=[json.loads(s) for s in Path('batch.jsonl').read_text().splitlines()]
    excluded={tuple(json.loads(s)[0]) for s in Path('screen.jsonl').read_text().splitlines()}
    anchors={tuple(a):x for a,x in seeds if tuple(a) not in excluded}
    covered={}
    def add(row):
        abc=tuple(row['abc'])
        if abc not in anchors:raise ValueError(abc)
        if row['status']=='completed':
            marks=dict(row['marks'])
            assert int(row['bound'])==10**80 and all(x in marks for x in anchors[abc] if x<=10**80)
            assert all(0<x<=10**80 and y*y==prod(1+a*x for a in abc) for x,y in marks.items())
        if abc in covered:assert row==covered[abc]
        covered[abc]=row
    for p in [Path('wide.jsonl.gz'),*sorted(Path('wideparts').glob('*.gz'))]:
        for r in load_rows(p):add(r)
    todo=[(a,x,10**80,16000,35) for a,x in anchors.items() if a not in covered]
    shards=Path('wideparts');shards.mkdir(exist_ok=True)
    with ProcessPoolExecutor(max_workers=2) as pool:
        batch=[]
        for row in pool.map(project,todo,chunksize=4):
            add(row);batch.append(row)
            if len(batch)>=128 or len(covered)==len(anchors):
                payload=b''.join((json.dumps(z,separators=(',',':'))+'\n').encode() for z in batch)
                write(shards/f'{len(covered):06}.gz',gzip.compress(payload,mtime=0))
                batch=[]
    assert len(covered)==len(anchors)
    payload=b''.join((json.dumps(covered[a],separators=(',',':'))+'\n').encode() for a in sorted(covered))
    write(Path('wide-complete.jsonl.gz'),gzip.compress(payload,mtime=0))
    hist=Counter(str((r['status'],len(r.get('marks',[])))) for r in covered.values())
    write(Path('wide-final.json'),(json.dumps({'processed':len(covered),'histogram':dict(hist)},indent=2)+'\n').encode())
if __name__=='__main__':run()
