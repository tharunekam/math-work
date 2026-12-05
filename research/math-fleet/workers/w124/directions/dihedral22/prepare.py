"""Cayley graph reduction and matching starters for the dihedral order-22 action."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import argparse,json

Q=11
def multiply(x,y):
    i,b=x%Q,x//Q
    j,c=y%Q,y//Q
    return (i+j*(1-2*b))%Q + Q*(b^c)
def inverse(x):
    return x if x>=11 else -x%11
def normalize(conn):
    return min(tuple(sorted((u*(v%11)+(t if v>=11 else 0))%11+(11 if v>=11 else 0)
                       for v in conn)) for u in range(1,11) for t in range(11))
def connection_sets():
    allsets=set()
    for f in [0,2,4,6]:
        for r in combinations(range(1,6),(6-f)//2):
            for s in combinations(range(11),f):
                allsets.add(normalize(tuple(r)+tuple(11-y for y in r)+tuple(11+x for x in s)))
    return sorted(allsets)
def instance(conn):
    edges=sorted({tuple(sorted((x,multiply(x,s)))) for x in range(22) for s in conn})
    assert len(edges)==66
    eid={a:i for i,a in enumerate(edges)}
    act=[[eid[tuple(sorted((multiply(g,u),multiply(g,v))))] for u,v in edges] for g in range(22)]
    reflection=act[11]
    fixed=[u for u in range(66) if reflection[u]==u]
    trans=[(u,reflection[u]) for u in range(66) if u<reflection[u]]
    assert len(fixed)==sum(c>=11 for c in conn)
    # Adjacent graph edges are already covered by a star block.
    classes={};lengths=[]
    for p in combinations(range(66),2):
        if p in classes or set(edges[p[0]])&set(edges[p[1]]):continue
        orb={tuple(sorted((g[p[0]],g[p[1]]))) for g in act}
        for member in orb:classes[member]=len(lengths)
        lengths.append(len(orb))
    rows=[]
    for include in ([False,True] if fixed else [False]):
        init=fixed if include else []
        for rest in combinations(trans,(6-len(init))//2):
            row=sorted(init+[x for pair in rest for x in pair])
            ps=list(combinations(row,2))
            if any(p not in classes for p in ps):continue
            counted=Counter(classes[p] for p in ps)
            if any(11*k!=lengths[c] for c,k in counted.items()):continue
            rows.append([row,sorted(counted)])
    return dict(connection=conn,edges=edges,classes=lengths,rows=rows)
def main(dst):
    targets=connection_sets()
    for i,row in enumerate(targets):
        design=instance(row)
        name=f'g{i:02d}'
        with (dst/(name+'.json')).open('w') as out:json.dump(design,out,separators=(',',':'))
        with (dst/(name+'.txt')).open('w') as out:
            print(len(design['classes']),len(design['rows']),file=out)
            for block,cols in design['rows']:print(len(cols),*cols,file=out)
        print(json.dumps(dict(instance=name,connection=row,fixed=len([s for s in row if s>=11]),
                              columns=len(design['classes']),options=len(design['rows']))),flush=True)
if __name__=='__main__':
    parser=argparse.ArgumentParser();parser.add_argument('folder',type=Path)
    main(parser.parse_args().folder)
