from collections import defaultdict
from itertools import combinations_with_replacement
from math import gcd

def three_unique(row):
    labels=[sum(x) for x in combinations_with_replacement(row,3)]
    return len(labels)==len(set(labels))

def normalize(vector):
    d=0
    for x in vector:
        d=gcd(d,x)
    if not d:
        return vector
    p=next(x for x in vector if x)
    if p<0:
        d=-d
    return [x//d for x in vector]

def profile(row,black):
    assert three_unique(row)
    n=len(row)
    white=[j for j in range(n) if j not in black]
    fibres=defaultdict(list)
    for u,v in combinations_with_replacement(black,2):
        for x,y in combinations_with_replacement(white,2):
            fibres[row[u]+row[v]+row[x]+row[y]].append((u,v,x,y))
    basis={}
    selected=[]
    nrelations=0
    for label,tuples in sorted(fibres.items()):
        first=tuples[0]
        for second in tuples[1:]:
            nrelations+=1
            col=[0]*n
            for i in first: col[i]+=1
            for i in second: col[i]-=1
            for p in sorted(basis):
                if col[p]:
                    col=normalize([v*basis[p][p]-w*col[p] for v,w in zip(col,basis[p])])
            if any(col):
                p=next(i for i,v in enumerate(col) if v)
                basis[p]=normalize(col)
                selected.append((first,second))
    assert len(basis)<=n-3
    return len(fibres),nrelations,n-len(basis),selected

rows=[
 [0,6,14,23,47,68,120,252,324,540,941,1556,2027,2723,3128,3746,4860,5586,6582,7826],
 [0,6,14,23,47,68,120,252,324,540,725,1513,1930,2779,3532,4370,5284,6097,7145,8294,9358],
]
for ri,row in enumerate(rows,1):
    for k in [8,10,12,14,16,18,len(row)]:
        A=row[:k]
        for name,black in [('halves',list(range(k//2))),('parity',list(range(0,k,2)))]:
            M,eq,nullity,selected=profile(A,black)
            print(ri,k,name,'labels',M,'base_relations',eq,'rational_dimension',nullity)
            if ri==1 and k==len(row) and name=='halves':
                print('independent_pairs',selected)
