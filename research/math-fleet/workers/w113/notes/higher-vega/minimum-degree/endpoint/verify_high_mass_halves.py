"""Exact upper bounds for the two explicit high-mass half policies."""
import itertools
import json
from fractions import Fraction as F
from pathlib import Path


def det(m):
    if len(m)==1:
        return m[0][0]
    return sum((-1)**j*z*det([r[:j]+r[j+1:] for r in m[1:]]) for j,z in enumerate(m[0]))


def polys(p, heavy):
    a,b,c = p
    h = F(1,3)-a-b-c
    if heavy:
        return [a*(a+h)+b*(b+h)+(a+b+c+2*h)*(c-F(1,6)), (2*a+h)/6]
    return [(F(1,3)-c)/6-a*b, c*(2*a+h+F(1,6)-c)]


def check(heavy):
    rows = [(0,1,0,0),(0,-1,1,0),(0,0,-1,1),(-F(3,8),1,1,1),
            (F(1,2),-1,-1,-1),(F(1,3),0,-1,-1),
            (-F(1,6),0,0,1) if heavy else (F(1,6),0,0,-1)]
    rows = [list(map(F,r)) for r in rows]
    corners = set()
    for face in itertools.combinations(rows,3):
        A = [r[1:] for r in face]
        d = det(A)
        if not d:
            continue
        p = tuple(det([[(-face[i][0] if k==j else A[i][k])
                        for k in range(3)] for i in range(3)])/d for j in range(3))
        if all(r[0]+sum(x*y for x,y in zip(r[1:],p))>=0 for r in rows):
            corners.add(p)
    assert len(corners)==4
    initial = sorted(corners)
    assert det([[p[i]-initial[0][i] for i in range(3)] for p in initial[1:]])
    records = []
    def go(v,path):
        assert len(path)<24
        val = [polys(p,heavy) for p in v]
        up = [-1,-1]
        splits = []
        for i in range(4):
            for j in range(i+1):
                mid = tuple((a+b)/2 for a,b in zip(v[i],v[j]))
                w = polys(mid,heavy)
                for k in range(2):
                    up[k] = max(up[k],2*w[k]-(val[i][k]+val[j][k])/2)
                if i!=j:
                    splits.append((sum((a-b)**2 for a,b in zip(v[i],v[j])),-i,-j,mid))
        branch = min(range(2),key=lambda k:up[k])
        if up[branch]<F(1,50):
            records.append((path,branch,str(up[branch])))
            return
        _,i,j,mid = max(splits)
        for word,k in [('0',-i),('1',-j)]:
            w=v.copy()
            w[k]=mid
            go(w,path+word)
    go(initial,'')
    return {'vertices':[list(map(str,p)) for p in initial], 'terminal_policies':records,
            'terminal_count':len(records),'maximum':str(max(F(r[2]) for r in records))}


def main():
    p={'minimum_outer_mass':'3/8','energy_target':'1/50','no_heavy_phase':check(False),
       'heavy_phase':check(True)}
    print(json.dumps(p,indent=2,sort_keys=True))


if __name__ == '__main__':
    main()
