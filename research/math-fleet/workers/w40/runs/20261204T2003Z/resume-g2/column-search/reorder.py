"""Order tentative clause deletions by how often each ordinal is shared by other cases."""
from collections import Counter,defaultdict
from pathlib import Path
import argparse
p=argparse.ArgumentParser(description=__doc__);p.add_argument('input',type=Path);p.add_argument('out',type=Path)
p.add_argument('--method',choices=['rare','endpoint','reverse'],default='rare');a=p.parse_args()
rows=[];freq=Counter();end=defaultdict(Counter)
for row in a.input.read_text().splitlines():
    u,v,count,work,*rs=row.split(); ids=list(map(int,rs));rows.append((u,v,count,work,ids));freq.update(ids)
    end[u].update(ids)
    if u!=v:end[v].update(ids)
with a.out.open('w') as f:
    for u,v,n,w,ids in rows:
        if a.method=='rare': ids.sort(key=lambda x:(freq[x],x))
        elif a.method=='endpoint': ids.sort(key=lambda x:(end[u][x]+end[v][x],freq[x],x))
        else:ids.reverse()
        print(u,v,n,w,*ids,file=f)
