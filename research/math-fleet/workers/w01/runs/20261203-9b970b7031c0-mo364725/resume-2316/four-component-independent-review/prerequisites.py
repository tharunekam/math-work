"""Physical tetrahedron enumeration and terminal-cut cofactors, independent of the author's code."""
from collections import Counter
from itertools import combinations, permutations, product
from pathlib import Path
import json
import sys
sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent.parent / 'three-component-review'))
from incidence import records, physical_locks, tot
from sink import partitions


def local():
    c = Counter()
    for blocks in partitions(list(range(7))):
        labels = [0]*6
        positive = sorted([b for b in blocks if 6 not in b], key=min)
        for i, b in enumerate(positive, 1):
            for k in b:
                labels[k] = i
        for signs in product(*[(-1,1) if x else (1,) for x in labels]):
            faces = records([a*b for a,b in zip(labels,signs)])
            if faces is None or any(len(groups)>2 for _,_,groups,_,_ in faces):
                continue
            tri = [f for f in faces if len(f[1]) == 3]
            ordinary = []
            for _,occ,groups,_,t in faces:
                if len(occ) == 2:
                    a,b = groups[t]
                    ordinary.append((a[0],b[0],bool(a[1]+b[1])))
            for n in range(1,len(positive)+1):
                for subset in combinations(range(1,len(positive)+1),n):
                    S = set(subset)
                    enter = [(s,t) for _,_,_,s,t in tri if s not in S and t in S]
                    if len(dict(enter)) != len(set(enter)):continue
                    internal = [(g[t],t in S) for _,_,g,s,t in tri if s in S]
                    if any(not to_sink or abs(tot(g))!=len(g) for g,to_sink in internal):continue
                    locked = [[v for v,sgn in group] for group,_ in internal]
                    if not physical_locks(locked,ordinary):continue
                    for j in subset:
                        aimed = [(sgn,g[t],s) for sgn,_,g,s,t in tri if s!=t and t==j]
                        locked_extra = [[v for v,sgn in g[t]] for _,_,g,s,t in tri if t==j and s not in S]
                        k = sum(sgn*tot(group)//2 for sgn,group,s in aimed)
                        c['any']+=1
                        if physical_locks(locked+locked_extra,ordinary):
                            c['locked']+=1
                            assert k==0
                        if k%2:
                            c['odd']+=1
                            assert len(aimed)==2 and all(s not in S for _,_,s in aimed)
                            assert sorted(abs(tot(group)) for _,group,s in aimed)==[0,2]
                            assert len(ordinary)==2
                            assert any(t==j and len(occ)==2 and tot(g[j]) for _,occ,g,_,t in faces)
    return dict(c)

def determinant(matrix):
    ans=0
    for p in permutations(range(len(matrix))):
        m=1
        for i,k in enumerate(p):
            m*=matrix[i][k]*(-1)**sum(l>k for l in p[:i])
        ans+=m
    return ans

def cuts():
    top=((0,0,1,2),(0,0,1,-2),(1,0,0,2),(1,0,0,-2),(0,0,2,1),(0,0,-2,1),
         (0,1,2,0),(0,1,-2,0),(1,0,0,0),(0,1,0,0),(0,0,0,0))
    cof=[(cols,[(-1)**i*determinant([top[j] for j in cols if j!=k]) for i,k in enumerate(cols)])
         for cols in combinations(range(len(top)),5)]
    exceptions=[]
    for corner,h,u in product(range(4),range(2),(-1,0,1)):
        x,y,z,w=[int(i==corner) for i in range(4)]
        d=(x+y,-z-w,x+z,-y-w,h,h,0,0,u,0,1)
        if all(abs(sum(a*d[k] for a,k in zip(v,cols)))!=1 for cols,v in cof):
            exceptions.append([corner,h,u])
    assert exceptions==[[0,0,-1],[1,0,1],[2,0,-1],[3,0,1]]
    return exceptions

if __name__=='__main__':
    print(json.dumps(dict(local=local(),nonunit_cuts=cuts()),indent=2))
