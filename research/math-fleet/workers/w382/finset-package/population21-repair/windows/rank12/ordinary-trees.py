from pathlib import Path
from functools import lru_cache
import csv,json
full=(1<<22)-1
def permitted(w):
    ban=0
    for d in range(1,30):
        ban |= ((w>>d)&(w>>(2*d))&(w>>(3*d)))|((w<<d)&(w>>d)&(w>>(2*d)))|((w<<(2*d))&(w<<d)&(w>>d))|((w<<(3*d))&(w<<(2*d))&(w<<d))
    return full&~ban
def cut(on,off):
    pool=permitted(on)&~off
    if pool.bit_count()<9:return '.leaf',1
    cand=[i for i in range(22) if (pool&~on)>>i&1]
    if not cand:raise ValueError((on,off))
    j=min(cand,key=lambda i:((permitted(on|(1<<i))&~off).bit_count(),i))
    left,x=cut(on,off|(1<<j));right,y=cut(on|(1<<j),off)
    return f'(.split {j} {left} {right})',x+y+1
rows=[]
for r in csv.DictReader(Path('rank12.tsv').open(),delimiter='\t'):
    if int(r['max_front'])!=1:continue
    s,b=int(r['suffix']),int(r['failed_singletons'])
    t,n=cut(s<<22,full^b)
    rows.append([s,b,t,n])
Path('ordinary-trees.json').write_text(json.dumps(rows,separators=(',',':'))+'\n')
print(len(rows),sum(r[3] for r in rows),max(r[3] for r in rows),sum(r[3]==1 for r in rows),flush=True)
