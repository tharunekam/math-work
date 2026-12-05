"""Find six integer viewing maps of one point set; verify the cover by exact coordinates."""
from fractions import Fraction
from itertools import combinations,product
from pathlib import Path
from runpy import run_path
import json

here=Path(__file__).resolve().parent
audit=run_path(str(here/'convex-check.py'))
cover=run_path(str(here/'catalog-cover.py'))
seed=[(0,10),(4,0),(8,11),(11,53),(14,12),(16,1),(18,13),(20,2),
      (46,3),(54,4),(66,5),(164,6),(174,7),(186,8),(204,9)]
mandatory=[7,15,23,31,39,47]

def directions():
    ties=sorted({Fraction(y-v,u-x) for (x,y),(u,v) in combinations(seed,2)})
    directions={(1,0)}
    for l,r in zip([None]+ties,ties+[None]):
        for q in range(1,5000):
            lo=(l*q).__floor__()+1 if l is not None else -10**8
            hi=(r*q).__ceil__()-1 if r is not None else 10**8
            if lo<=hi:
                directions.add((min(max(0,lo),hi),q))
                break
        else:
            raise ValueError('missing projection')
    return directions

def main():
    masks=[cover['mask_for_word'](w) for w in range(8192)]
    options={}
    for a,b in directions():
        for h,k in product((1,-1),repeat=2):
            # Scaled orthogonal coordinates. h*k is the orientation sign of the map.
            pts=sorted((h*(a*x+b*y),k*(-b*x+a*y)) for x,y in seed)
            assert all(p[0]<q[0] for p,q in zip(pts,pts[1:]))
            turns={t:audit['area'](*(pts[i] for i in t))>0 for t in
                   sorted(combinations(range(15),3),key=lambda t:t[::-1])}
            w=sum(1<<i for i in range(13) if turns[i,i+1,i+2])
            mask=masks[w]
            if not any(mask&(1<<m) for m in mandatory):
                continue
            cup,cap=cover['longest'](turns)
            if cup>4 or cap!=5:
                continue
            record=dict(A=h*a,B=h*b,C=-k*b,D=k*a,word=w,mask=mask)
            options.setdefault(mask,[]).append(record)
    groups=[[m for m in options if m&(1<<i)] for i in mandatory]
    def cost(row):
        a,b,c,d=(row[x] for x in 'ABCD')
        return (a*d-b*c<0,a*a+b*b,a,b,c,d)
    best=None
    for combo in product(*groups):
        if cover['union'](combo)!=cover['full']:
            continue
        rows=[min(options[m],key=cost) for m in combo]
        score=(sum(cost(r)[0] for r in rows),max(cost(r)[1] for r in rows),
               sum(cost(r)[1] for r in rows),tuple(cost(r) for r in rows))
        if best is None or score<best[0]:
            best=(score,rows)
    assert best is not None
    sets=[]
    for row in best[1]:
        a,b,c,d=(row[k] for k in 'ABCD')
        pts=sorted((a*x+b*y,c*x+d*y) for x,y in seed)
        sets.append(pts)
    output=dict(seed=seed,maps=best[1],coordinates=sets)
    (here/'six-lists.json').write_text(json.dumps(output,indent=2)+'\n')
    print([(r['A'],r['B'],r['C'],r['D'],r['word']) for r in best[1]],
          'reflections',best[0][0])
if __name__=='__main__':
    main()
