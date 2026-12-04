from pathlib import Path
import hashlib,json,gzip
d=Path(__file__).resolve().parent;base=d.parent;original=base/'independent-route'/'seed-pool-union.txt'
old=set(map(int,original.read_text().split()));pool=set(old);counts={}
def add(name,rows):
    before=len(pool)
    for coef,xs in rows:pool.update(map(int,coef));pool.update(map(int,xs))
    counts[name]=len(pool)-before
s=json.loads((base/'pell-specializations'/'first16-summary.json').read_text())
print('schema',s['cases'][0].keys())
add('first16',[(r['abc'],r['all_x'])for r in s['cases']])
r=json.load(gzip.open(base/'four-family-jumps'/'receipts.json.gz'));add('114 four-family',[(v['abc'],v['all_x'])for v in r])
r=[json.loads(q.read_text())for q in (base/'jurasic-2026'/'primitive-results').glob('*.json')];r+=json.loads((base/'jurasic-2026'/'pair-family-results.json').read_text())['rows'];assert len(r)==44
add('44 Jurasic',[(v['triple'],v['positive'])for v in r])
assert min(pool)==1
(d/'pool.tsv').write_text(''.join(f'{v}\t{int(v in old)}\n'for v in sorted(pool)))
stats=dict(old_sha256=hashlib.sha256(original.read_bytes()).hexdigest(),old=len(old),new=len(pool-old),new_by_source=counts,total=len(pool),max_digits=max(len(str(v))for v in pool))
(d/'pool.json').write_text(json.dumps(stats,indent=2)+'\n');print(stats)
