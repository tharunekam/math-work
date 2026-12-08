"""Exact torus projection with FLINT. Input is a signed integral Laurent system."""
import argparse
import json
import subprocess
from pathlib import Path
from flint import fmpz_mpoly_ctx, fmpz_poly

ctx = fmpz_mpoly_ctx.get(('p', 'q'))
P,Q = ctx.gens()
X = fmpz_poly([0,1])

def primitive_laurent(terms):
    if not terms:
        return ctx.constant(0)
    u, v = min(t[0] for t in terms), min(t[1] for t in terms)
    return ctx.from_dict({(a-u,b-v):int(c) for a,b,c in terms})

def univariate(f):
    coeffs=f.to_dict()
    assert all(j==0 for i,j in coeffs)
    return fmpz_poly([coeffs.get((i,0),0) for i in range(1+max(a for a,b in coeffs))])

def traces(f):
    """An irreducible rational minimal polynomial containing a unit phase is reciprocal."""
    out=set()
    for h,_ in f.factor()[1]:
        a=list(map(int,h.coeffs()))
        if len(a)<=2 or a!=a[::-1] or a==[1,0,1]:
            continue
        assert len(a)%2==1
        d=len(a)//2
        t=fmpz_poly([a[d]])
        u,v=fmpz_poly([2]),X
        for j in range(1,d+1):
            t+=a[d+j]*v
            u,v=v,X*v-u
        out.add(tuple(map(int,t.coeffs())))
    return out

def solve(row):
    guards=[primitive_laurent(t) for t in row['guards']]
    seed=primitive_laurent(row['seed'])
    result={'id':row['id'],'word':row['word'],'polys':[]}
    if not all(guards):
        return result
    groups=[[primitive_laurent(t) for t in g] for g in row['groups']]
    if not seed:
        return {**result,'wild':True}
    supports=set()
    residual=[]
    for f,_ in seed.factor()[1]:
        if any(not (g%f) for g in guards):
            continue
        if f.degrees()[1]==0:
            supports.update(traces(univariate(f)))
            continue
        finite=[c for c in groups if c and all(g%f for g in c)]
        if not finite:
            residual.append(str(f))
            continue
        # One entire disjunction suffices for a necessary finite projection.
        group=min(finite,key=lambda c:sum(len(g) for g in c))
        for g in group:
            R=f.resultant(g,'q')
            assert R, (f,g)
            supports.update(traces(univariate(R)))
    result['polys']=[[str(v) for v in p] for p in sorted(supports,key=lambda a:(len(a),a))]
    if residual:
        result['curves']=residual
        result['wild']=True
    return result

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('source',type=Path)
    parser.add_argument('start',type=int)
    parser.add_argument('end',type=int)
    parser.add_argument('output',type=Path)
    a=parser.parse_args()
    rows=[]
    for i in range(a.start,a.end):
        raw=json.loads(subprocess.check_output(['node',str(a.source.resolve()),str(i)]))
        rows.append(solve(raw))
    a.output.write_text(json.dumps(rows,separators=(',',':'))+'\n')
