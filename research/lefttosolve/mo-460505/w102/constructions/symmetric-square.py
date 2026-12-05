"""Embedding-independent obstruction on the 135 pair-sum points of nine stabilized rows."""
from collections import Counter
from itertools import combinations,combinations_with_replacement,product
import hashlib,json,random,runpy,sys
from pathlib import Path
root=Path(__file__).parent
bose=runpy.run_path(str(root/'bose-fragment.py'))
rowpairs=list(combinations_with_replacement(range(9),2)); pidx={p:i for i,p in enumerate(rowpairs)}
square_rows=[(a,b,t)for a,b in rowpairs for t in range(3)]

def model(spec):
    triples=[(3*i,3*i+1,3*i+2)for i in range(9)]+[(3*a+t,3*b+t,3*c+(t+1)%3)for a,b,c in spec for t in range(3)]
    join=[[y if y==x else -1 for y in range(27)]for x in range(27)]
    for tr in triples:
        for x,y in combinations(tr,2):z,=set(tr)-{x,y};join[x][y]=join[y][x]=z
    sq=[[-1]*135 for _ in range(135)]
    for i,(a,b,t) in enumerate(square_rows):
        for j,(c,d,u) in enumerate(square_rows[:i]):
            verts=sorted(set((a,b))&set((c,d)))
            for v in verts:
                x=b if a==v else a;y=d if c==v else c;z=join[3*x+t][3*y+u]
                k=pidx[tuple(sorted((v,z//3)))]*3+z%3
                assert sq[i][j] in (-1,k)
                sq[i][j]=sq[j][i]=k
    return sq

def obstruction(sq, seed, full=False):
    pts=list(seed); seen=set(seed); trace=[];pending=False
    for i,x in enumerate(pts):
        for y in pts[:i]:
            z=sq[x][y]
            if z==-1:pending=True;continue
            if z not in seen:
                seen.add(z);pts.append(z)
                if full:trace.append((x,y,z))
                if len(pts)==28:return ('overlarge',tuple(seed),trace)
    if not pending and 3<len(pts)<27:return('closed_small',tuple(seed),trace)
    return None

def test(spec):
    sq=model(spec)
    # Start with the triangle of pair-sum rows (ij,jk,ki), exhausting the nine
    # choices of phases modulo common vertical translation.
    for i,j,k in combinations(range(9),3):
        for b,c in product(range(3),repeat=2):
            seed=(3*pidx[i,j],3*pidx[j,k]+b,3*pidx[i,k]+c)
            fail=obstruction(sq,seed)
            if fail:return obstruction(sq,seed,True)
    # Every partial operation preserves a common shift of the phase. Every seed
    # can therefore be translated to have at least one phase-zero point.
    for x,y,z in combinations(range(135),3):
        if x%3:continue
        fail=obstruction(sq,(x,y,z))
        if fail:return obstruction(sq,(x,y,z),True)
    return None

if __name__=='__main__':
    n=int(sys.argv[1]) if len(sys.argv)>1 else 1
    base=json.loads((root/'bose-fragment.json').read_text())['bose_triples'];hist=Counter();first=None;digest=hashlib.sha256()
    for i in range(n):
        spec=base if i==0 else bose['bose_design'](set(range(9)))
        hit=test(spec);status=hit[0] if hit else 'pass';hist[status]+=1
        digest.update(repr((spec,hit)).encode());
        if first is None and hit:first={'specification':spec,'obstruction':hit[0],'seed':hit[1],'trace':hit[2]}
    print(json.dumps({'designs':n,'histogram':hist,'ordered_digest':digest.hexdigest(),'pair_sum_rows':rowpairs,'first':first},indent=2))
