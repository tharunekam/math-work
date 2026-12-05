"""Exact physical cofactor checks on the 29-column residual families, without dependencies."""
from fractions import Fraction
from itertools import combinations
import json
from pathlib import Path

def vertices(t):
    return [i for i in range(t.bit_length()) if t>>i&1]

def boundary(t):
    return {t^(1<<i):(-1)**j for j,i in enumerate(vertices(t))}

def matrix(facets):
    columns=[boundary(t) for t in facets]
    ridges=sorted(set().union(*columns))
    return ridges,[[c.get(r,0) for c in columns] for r in ridges]

def binary_rows(m):
    pivots={}
    keep=[]
    for i,row in enumerate(m):
        w=sum(1<<j for j,c in enumerate(row) if c%2)
        while w:
            p=w&-w
            if p not in pivots:
                pivots[p]=w
                keep.append(i)
                break
            w^=pivots[p]
    return keep

def inverse(square):
    n=len(square)
    a=[[Fraction(v) for v in row]+[Fraction(i==j) for j in range(n)]
       for i,row in enumerate(square)]
    det=1
    for j in range(n):
        p=next(i for i in range(j,n) if a[i][j])
        if p!=j:
            det=-det
            a[p],a[j]=a[j],a[p]
        h=a[j][j]
        det*=h
        a[j]=[v/h for v in a[j]]
        for i in range(n):
            if i!=j and a[i][j]:
                b=a[i][j]
                a[i]=[x-b*y for x,y in zip(a[i],a[j])]
    return int(det),[row[n:] for row in a]

def physical(facets):
    rows,a=matrix(facets)
    q=binary_rows(a)
    assert len(q)==len(facets)
    det,inv=inverse([a[i] for i in q])
    assert abs(det)==3
    cofaces=sorted(sum(1<<v for v in t) for t in combinations(range(8),5))
    extras=[]
    for y in cofaces:
        if y in facets: continue
        target=boundary(y)
        if not set(target)<=set(rows): continue
        rhs=[target.get(rows[i],0) for i in q]
        x=[sum(u*v for u,v in zip(row,rhs)) for row in inv]
        if any(sum(c*b for c,b in zip(row,x))!=target.get(r,0) for r,row in zip(rows,a)):
            continue
        if all(v.denominator==1 for v in x):
            extras.append([y,None])
            continue
        replacements=[(facets[j],int(det*v)) for j,v in enumerate(x) if abs(det*v)==1]
        assert replacements, (facets,y,x)
        extras.append([y,replacements[0]])
    assert any(w for _,w in extras)
    return dict(facets=facets,pivots=[rows[i] for i in q],det=det,
                same_span_extra_columns=extras)

def main():
    closed=[]
    terms=[]
    for line in Path("five-set-carriers-29.log").read_text().splitlines():
        s=line.split()
        if s[0]=="terminal":
            terms.append(list(map(int,s[3:])))
        else:
            v=int(s[1])
            link=list(map(int,s[3:s.index("welded")]))
            for h in terms:
                closed.append(sorted(h+[t|(1<<(v-1)) for t in link]))
            terms.clear()
    assert not terms and sorted(map(len,closed))==[28,29,29]
    core=closed[0]
    assert len(core)==28 and max(core)<256
    rows=set().union(*(set(boundary(t)) for t in core))
    single=[sum(1<<i for i in t) for t in combinations(range(8),5)]
    single=[t for t in single if len(set(boundary(t))-rows)==1]
    assert len(single)>0
    records=[physical(f) for f in closed[1:]]
    records.extend(physical(sorted(core+[s])) for s in single)
    print("closed 29 presentations",len(closed)-1,"single outside-row extensions",len(single))
    print("maximal physical-span extras",max(len(z["same_span_extra_columns"]) for z in records))
    print("outside physical columns with direct units",
          sum(p is not None for z in records for y,p in z["same_span_extra_columns"]))
    Path("five-set-carriers-29-exchanges.json").write_text(json.dumps(records,separators=(",",":"))+"\n")

if __name__ == "__main__":
    main()
