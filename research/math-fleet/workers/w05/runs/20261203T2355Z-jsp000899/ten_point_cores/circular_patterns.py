"""Enumerate explicit cyclic ten-site patterns; no metric completeness assumed."""
from itertools import combinations
from pathlib import Path
import collections, json

def invariant(m):
    n=len(m)
    colors=sorted({m[i][j] for i in range(n) for j in range(i)})
    ds={c:[sum(m[i][j]==c for j in range(n) if i!=j) for i in range(n)] for c in colors}
    es={c:sum(ds[c])//2 for c in colors}
    stars=sorted(sorted((es[c],ds[c][i]) for c in colors) for i in range(n))
    return ''.join(f'{e},' for e in sorted(es.values()))+';'+''.join(''.join(f'{e}:{d},' for e,d in s)+';' for s in stars)

def matrix(n,vertices,center):
    indices=list(vertices)+([-1] if center else [])
    center_color=n//6 if n%6==0 else n
    return [[0 if a==b else center_color if a==-1 or b==-1 else min((a-b)%n,(b-a)%n) for b in indices] for a in indices]

if __name__=='__main__':
    base=Path(__file__).parent
    rows={r['invariant']:r for r in map(json.loads,(base/'lattice25.jsonl').read_text().splitlines())}
    initial=len(rows);circular={}
    for center in [False,True]:
        for n in range(9 if center else 10,14):
            for vertices in combinations(range(n),9 if center else 10):
                m=matrix(n,vertices,center)
                palette={m[i][j] for i in range(10) for j in range(i)}
                if len(palette)>6:continue
                key=invariant(m)
                if key not in rows:
                    r={'regular_order':n,'vertices':vertices,'center':center,'matrix':m,'invariant':key}
                    rows[key]=r;circular[key]=r
    (base/'circular.json').write_text(json.dumps(list(circular.values()),indent=2)+'\n')
    (base/'combined.json').write_text(json.dumps(list(rows.values()),indent=2)+'\n')
    print(json.dumps({'lattice_invariants':initial,'additional_circular_invariants':len(circular),'combined_invariants':len(rows),'circular_types':dict(collections.Counter(f'R{r["regular_order"]},center={r["center"]}' for r in circular.values()))},indent=2))
