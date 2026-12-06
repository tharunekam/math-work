"""Combine adjacent verified pieces when their total stays within a given bound."""
import json,sys
from pathlib import Path
plan=json.loads(Path(sys.argv[1]).read_text())
limit=int(sys.argv[3]);g=plan['groups']
def normalize(i):
    region=dict(g[i]); deps=[]
    for j in region['deps']:deps.append(normalize(j))
    while True:
        options=[(d['count'],n) for n,d in enumerate(deps) if region['count']+d['count']<=limit]
        if not options:break
        _,n=min(options);d=deps[n];region['count']+=d['count'];deps[n:n+1]=d['deps']
    region['deps']=deps;return region
root=normalize(len(g)-1);out=[]
def save(d):
    deps=[save(c) for c in d['deps']];out.append(dict(d,deps=deps));return len(out)-1
save(root)
assert sum(x['count'] for x in out)==plan['size'] and max(x['count'] for x in out)<=limit
assert sum(len(x['deps']) for x in out)==len(out)-1
plan.update(groups=out,bound=limit,pre_merge_groups=len(g))
Path(sys.argv[2]).write_text(json.dumps(plan)+'\n')
print(len(g),len(out),max(d['count'] for d in out))
