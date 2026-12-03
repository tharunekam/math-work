"""Projection counts for 15-hole boards; these are necessary conditions only."""
from collections import Counter
from itertools import product

Q = [(-1,-1),(-1,1),(1,-1),(1,1)]
R = [(-1,0),(0,1),(1,0),(0,-1)]
EDGES = [(0,1),(1,3),(2,3),(0,2)]

def orbit(values, labels):
    possibilities=[]
    for turn in range(4):
        for mirror in (1,-1):
            table={}
            for (x,y),v in zip(labels,values):
                u,w=x,y*mirror
                for _ in range(turn):
                    u,w=w,-u
                table[u,w]=v
            possibilities.append(tuple(table[p] for p in labels))
    return min(possibilities)

def report():
    rows=[[] for _ in range(3)]
    detailed=[[] for _ in range(4)]
    for q in product(range(2,10),repeat=4):
        outside=sum(q)
        if outside>15:
            continue
        rest=15-outside
        adj=all(q[i]+q[j]>=5 for i,j in EDGES)
        full=adj and outside>=11
        for tested,values in zip((True,adj,full),rows):
            if tested:
                values.append(q+(rest,))
        for rays in product(range(rest+1),repeat=4):
            center=rest-sum(rays)
            if center not in (0,1):
                continue
            old=all(q[i]+q[j]+r>=5 for (i,j),r in zip(EDGES,rays))
            values=q+rays+(center,)
            for condition,bag in zip((True,old,adj,full),detailed):
                if condition:
                    bag.append(values)
    for label, vs in (('corner baseline/adjacent/four',rows),('ray baseline/old strip/adjacent/four',detailed)):
        print(label)
        for v in vs:
            labels=Q+([(0,0)] if len(v[0])==5 else R+[(0,0)])
            print(len(v),'oriented;',len({orbit(row,labels) for row in v}),'dihedral orbits')
    by_cross=Counter(row[-1] for row in rows[2])
    print('surviving aggregate cross totals',dict(sorted(by_cross.items())))
    return rows,detailed

if __name__=='__main__':
    report()
