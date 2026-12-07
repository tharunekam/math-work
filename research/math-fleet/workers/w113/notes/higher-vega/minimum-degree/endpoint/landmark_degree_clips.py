from fractions import Fraction as F
from pathlib import Path
from itertools import combinations
import json
from functools import lru_cache

def rank(rows):
    M=[list(map(F,row)) for row in rows];n=len(M[0]);r=0
    for p in range(n):
        i=next((u for u in range(r,len(M)) if M[u][p]),None)
        if i is None:continue
        M[i],M[r]=M[r],M[i];t=M[r][p];M[r]=[v/t for v in M[r]]
        for j in range(r+1,len(M)):
            if M[j][p]:
                t=M[j][p];M[j]=[a-t*b for a,b in zip(M[j],M[r])]
        r+=1
    return r

def clip_vertices(types,W,guards):
    B=[[p>>j&1 for p in types] for j in range(12)]
    A=[[int(not (a&b)) for b in types] for a in types];done=[]
    def value(w,g):
        return sum(w[j] for j in range(len(w)) if A[g][j])-F(1,3)
    @lru_cache(None)
    def is_edge(indices,binding):
        return len(indices)-rank([[r[j] for j in indices] for r in B+[A[h] for h in binding]])==1
    for g in guards:
        scores={w:value(w,g) for w in W};plus=[w for w in W if scores[w]>0];minus=[w for w in W if scores[w]<0]
        new={w for w in W if scores[w]>=0}
        for u in plus:
            for v in minus:
                indices=tuple(j for j in range(len(types)) if u[j] or v[j])
                binding=tuple(h for h in done if value(u,h)==value(v,h)==0)
                if is_edge(indices,binding):
                    a=scores[u];b=-scores[v];new.add(tuple((b*x+a*y)/(a+b) for x,y in zip(u,v)))
        W=sorted(new);done.append(g)
    return W

def build(doc,duals):
    labels=doc['labels'];vertices=doc['verts'];anchors={30,225,1793,2337,1601,1546,2322,2818,204,180,2100,1224}
    extras=[a for a in labels if a not in anchors];maxima=duals['maximal_masks'];ret=[]
    for mask in range(256):
        if not any(mask&m==mask for m in maxima):continue
        cols=[j for j,p in enumerate(labels) if p in anchors or mask>>extras.index(p)&1]
        W=[tuple(F(v[j+1],v[0]) for j in cols) for v in vertices if all(not s or j in cols for j,s in enumerate(v[1:]))]
        if not W or any(all(not w[j] for w in W) for j in range(len(cols))):continue
        types=[labels[j] for j in cols];W=clip_vertices(types,W,[j for j,t in enumerate(types) if t not in anchors])
        if not W or any(all(not w[j] for w in W) for j in range(len(cols))):continue
        ret.append(dict(mask=mask,types=types,vertices=[[str(a) for a in w] for w in W]))
    return ret
if __name__=='__main__':
    src=json.loads(Path('landmark-six-rational.json').read_bytes());duals=json.loads(Path('landmark-six-support-duals.json').read_bytes());cells=build(src,duals)
    Path('landmark-six-clipped.json').write_text(json.dumps(cells,separators=(',',':')))
    print([(c['mask'],len(c['types']),len(c['vertices'])) for c in cells],flush=True)
