"""Find a small common direction set with exact disjoint projection intervals on all nonincident solids."""
import itertools
import json
import math
from pathlib import Path

import numpy as np
from scipy.optimize import linprog

ROOT = Path(__file__).resolve().parent
PHI = (1 + 5**0.5) / 2


def sign(pair):
    a, b = pair
    m = 2*a + b
    if m*b >= 0:
        return (m+b > 0) - (m+b < 0)
    return ((m > 0) - (m < 0)) * ((m*m > 5*b*b) - (m*m < 5*b*b))


def lt(p,q):
    return sign((q[0]-p[0],q[1]-p[1])) > 0


def axes(M):
    for n in itertools.product(range(-M,M+1), repeat=3):
        first = next((x for x in n if x), 0)
        if first > 0 and math.gcd(*n) == 1:
            yield n


def dot(n,p):
    return (sum(x*c[0] for x,c in zip(n,p)),sum(x*c[1] for x,c in zip(n,p)))


def main():
    d = json.loads((ROOT/'solid-phi4.json').read_text())
    rods = d['rods']
    vs = [[[[a+c,b+e] for (a,b),(c,e) in zip(p,v)] for v in d['connectorVertices8']]
          for p in d['nodeCoordinates8']]
    vs.extend([[row[3] for row in r['worldRows']] for r in rods])
    pairs=[]
    for i,j in itertools.combinations(range(len(vs)),2):
        if i<57 and j>=57 and i in (rods[j-57]['u'],rods[j-57]['v']):
            continue
        if i>=57 and {rods[i-57]['u'],rods[i-57]['v']} & {rods[j-57]['u'],rods[j-57]['v']}:
            continue
        pairs.append((i,j))
    ij=np.asarray(pairs,dtype=int);I,J=ij.T
    floats=[np.asarray([[a+PHI*b for a,b in p] for p in obj]) for obj in vs]
    vv = np.concatenate(floats)
    starts=np.cumsum([0] + [len(v) for v in vs[:-1]])
    def hits(n):
        projections=vv@np.asarray(n);lo=np.minimum.reduceat(projections,starts);hi=np.maximum.reduceat(projections,starts)
        return (hi[I]<lo[J]-1e-8)|(hi[J]<lo[I]-1e-8)
    def packed(mask):
        return int.from_bytes(np.packbits(mask,bitorder='little').tobytes(),'little')
    inputs = list(axes(5))
    cover = {n:packed(hits(n)) for n in inputs}
    uncovered=(1<<len(pairs))-1
    combined=0
    for value in cover.values():combined|=value
    missing=uncovered & ~combined
    print('before bespoke',missing.bit_count(), 'of', len(pairs),flush=True)
    while missing:
        ix=(missing&-missing).bit_length()-1
        i,j=pairs[ix];a,b=floats[i],floats[j];offset=(np.mean(a,axis=0)+np.mean(b,axis=0))/2
        A=np.concatenate([np.c_[-(a-offset),-np.ones(len(a))],np.c_[b-offset,np.ones(len(b))]])
        lp=linprog(np.zeros(4),A_ub=A,b_ub=-np.ones(len(A)),bounds=[(None,None)]*4,method='highs')
        assert lp.success,(i,j)
        suggested=lp.x[:3]/np.max(np.abs(lp.x[:3]))
        for m in itertools.chain(range(1,257),(512,1024,4096,16384,65536,2**20,2**24)):
            n=tuple(int(round(z*m)) for z in suggested)
            g=math.gcd(*n);n=tuple(z//g for z in n)
            if next(z for z in n if z)<0:n=tuple(-z for z in n)
            ok=hits(n)
            if ok[ix]:
                choices=packed(ok);cover[n]=choices;missing &= ~choices;break
        else:raise RuntimeError(('integer-normal extraction failed',i,j,suggested))
    chosen=[]
    while uncovered:
        n,mask=max(cover.items(),key=lambda kv:(uncovered&kv[1]).bit_count())
        assert mask&uncovered
        chosen.append(n);uncovered&=~mask
    print('chosen normals',len(chosen),flush=True)
    # Recheck support intervals using arithmetic in Z[φ]. Every range includes its attaining source indices.
    ranges=[]
    for n in chosen:
        row=[]
        for obj in vs:
            values=[dot(n,v) for v in obj];lo=hi=0
            for i,x in enumerate(values):
                if lt(x,values[lo]):lo=i
                if lt(values[hi],x):hi=i
            row.append([values[lo],values[hi],lo,hi])
        ranges.append(row)
    assignments=[]
    use=[0]*len(chosen)
    for i,j in pairs:
        for k,row in enumerate(ranges):
            if lt(row[i][1],row[j][0]):assignments.append(k+1);break
            if lt(row[j][1],row[i][0]):assignments.append(-(k+1));break
        else:raise RuntimeError(('exact projections failed',i,j))
        use[k]+=1
    out={'objectOrder':'57 nodes followed by 171 rods, source index order',
         'normals':chosen,'nonincidentPairs':len(pairs),'pairsCoveredInOrder':use,
         'signedCertificateOrder':'lexicographic nonincident i<j, positive k+1 means max(i)<min(j), negative reversed',
         'axisIndex':assignments}
    path=ROOT/'global-projections.json';path.write_text(json.dumps(out,separators=(',',':'))+'\n')
    used = {(obj,abs(axis)-1) for pair,axis in zip(pairs,assignments) for obj in pair}
    sparse = []
    for obj,axis in sorted(used):
        lo, hi, ix, iy = ranges[axis][obj]
        sparse.append([obj,axis,ix,iy,list(lo),list(hi)])
    sizes = {'slots':len(sparse),'memberVertices':sum(len(vs[obj]) for obj,axis in used)}
    (ROOT/'projection-ranges.json').write_text(json.dumps({'rowOrder':['object','normal','minVertex','maxVertex',
            'minimum','maximum'],'rows':sparse,**sizes},separators=(',',':'))+'\n')
    print('exact sparse nonincident support cells',sizes,flush=True)
    print('full exact coverage',len(assignments),'normals',len(chosen),'bytes',path.stat().st_size,
          'integer max',max(abs(c) for n in chosen for c in n),'histogram',use,flush=True)


if __name__=='__main__':main()
