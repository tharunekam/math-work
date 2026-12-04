"""A color/vertex-invariant refinement hash; unequal hashes certify inequivalence.

Equal hashes are not asserted to certify isomorphism. Used only for a lower
bound on the number of distinct realizable patterns.
"""
import collections,hashlib,json
from pathlib import Path

base=Path(__file__).parent
def matrix(row):
    if 'matrix' in row:return row['matrix']
    p=row['points'];palette=row['palette'];n=len(p)
    def dist(a,b):x=a[0]-b[0];y=a[1]-b[1];return x*x+x*y+y*y
    return [[0 if i==j else palette.index(dist(p[i],p[j]))+1 for j in range(n)] for i in range(n)]

def refinement(m):
    n=len(m);adj=collections.defaultdict(set)
    for i in range(n):adj[('v',i)]
    for i in range(n):
        for j in range(i):
            e=('e',i,j);c=('c',m[i][j])
            for v in [('v',i),('v',j),c]:adj[e].add(v);adj[v].add(e)
    colors=sorted({m[i][j] for i in range(n) for j in range(i)})
    degrees={c:[sum(m[i][j]==c for j in range(n) if i!=j) for i in range(n)] for c in colors}
    profiles={c:tuple(sorted(degrees[c])) for c in colors}
    labels={v:v[0] for v in adj}
    for c in colors:labels[('c',c)]='c'+repr(profiles[c])
    for i in range(n):labels[('v',i)]='v'+repr(sorted((profiles[c],degrees[c][i]) for c in colors))
    for _ in range(8):
        labels={v:hashlib.sha256((labels[v]+'|'+','.join(sorted(labels[w] for w in ws))).encode()).hexdigest() for v,ws in adj.items()}
    return hashlib.sha256(','.join(sorted(labels.values())).encode()).hexdigest()

if __name__=='__main__':
    rs=list(map(json.loads,(base/'lattice25-all.jsonl').read_text().splitlines()))
    rs+=json.loads((base/'circular-all.json').read_text())+json.loads((base/'two_pentagons.json').read_text())
    out={};old=collections.defaultdict(set)
    for row in rs:
        m=matrix(row);key=refinement(m);old[row['invariant']].add(key)
        if key not in out:out[key]={**row,'matrix':m,'refinement_hash':key}
    (base/'refined_patterns.json').write_text(json.dumps(list(out.values()),indent=2)+'\n')
    print(json.dumps({'refinement_invariants':len(out),'weak_invariant_collisions':[(k,len(v)) for k,v in old.items() if len(v)>1],'families':dict(collections.Counter('lattice' if 'points' in r else 'pentagons' if 'family' in r else 'circular' for r in out.values()))},indent=2))
