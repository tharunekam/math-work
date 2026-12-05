"""Extract the previously omitted rank-two full-two-torsion allgens cohort."""
import concurrent.futures
import gzip
import hashlib
import json
from pathlib import Path
import sys
import urllib.request
import time

here = Path(__file__).resolve().parent
reference = here / 'deps'
sys.path.insert(0, str(reference))
from get_cremona_points import PIN, record

sources = json.loads((reference/'cremona-rank3.json.sources').read_text())
def shard(item):
    name, expected = item
    target = here/(name+'.jsonl.gz')
    if target.exists(): return
    mirrors = [
        f'https://raw.githubusercontent.com/JohnCremona/ecdata/{PIN}/allgens/{name}',
        f'https://cdn.jsdelivr.net/gh/JohnCremona/ecdata@{PIN}/allgens/{name}',
    ]
    for cycle in range(4):
        for url in mirrors:
            try:
                digest = hashlib.sha256()
                rows = []
                with urllib.request.urlopen(urllib.request.Request(url,headers={'User-Agent':'Mozilla/5.0'}),timeout=45) as data:
                    for line in data:
                        digest.update(line)
                        row = record(line,100000,499999,2)
                        if row and row['rank'] == 2: rows.append(row)
                if digest.hexdigest() != expected: raise ValueError('shard digest mismatch')
                temp=target.with_suffix('.tmp')
                with gzip.open(temp,'wt') as f:
                    for row in rows: f.write(json.dumps(row,separators=(',',':'))+'\n')
                temp.replace(target)
                print(name,len(rows),expected,flush=True)
                return
            except Exception as e:print('retry',name,type(e).__name__,str(e)[:50],flush=True)
        time.sleep(5*(cycle+1))
    raise RuntimeError(name)

with concurrent.futures.ThreadPoolExecutor(max_workers=5) as pool:
    list(pool.map(shard, sorted(sources.items())))
allrows=[]
for n in sorted(sources):
    with gzip.open(here/(n+'.jsonl.gz'),'rt') as f:allrows += [json.loads(s) for s in f]
assert len({x['id'] for x in allrows}) == len(allrows)
out=here/'upper-rank2.json.gz'
with gzip.open(out,'wt') as f:json.dump(allrows,f,separators=(',',':'))
print('total',len(allrows),'shards',len(sources),flush=True)
