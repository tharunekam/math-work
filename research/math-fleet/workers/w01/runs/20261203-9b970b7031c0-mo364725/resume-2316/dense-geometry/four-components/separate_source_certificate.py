"""Nonfork entering-triangle constraints and the four-component branch minor test."""
from collections import Counter
from itertools import combinations, permutations, product
import json
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from sink_transfer_certificate import classify
from locked_tetra_certificate import colors, FACES


def check(faces,sink,focus,locked_outer,counts):
    parent=list(range(6))
    def root(k):
        while parent[k]!=k:
            k=parent[k]
        return k
    ordinary=[]
    triples=[f for f in faces if f[0]==3]
    # The disjoint exterior attachment rule, sufficient locally on this tetrahedron.
    external=[f for f in triples if f[1] not in sink and f[2] in sink]
    if any(f[1]==g[1] and f[2]!=g[2] for f,g in combinations(external,2)):
        return
    for size,source,target,single,repeat,gain,sign in faces:
        if size==2:
            ordinary.append((repeat[0],repeat[1],bool(gain)))
            continue
        if source in sink and (target not in sink or abs(gain)!=len(repeat)):
            return
        if source in sink or (locked_outer and target==focus):
            for v in repeat[1:]:
                parent[root(v)]=root(repeat[0])
    if any(bad and root(a)==root(b) for a,b,bad in ordinary):
        return
    pairs=[(tuple(sorted((root(a),root(b)))),bad) for a,b,bad in ordinary]
    if any(a==b and (x or y) for (a,x),(b,y) in combinations(pairs,2)):
        return
    key='all_external_pairs_locked' if locked_outer else 'arbitrary_external_pairs'
    counts[key]+=1
    hit=[f for f in triples if f[3] is not None and f[2]==focus]
    total=sum(f[5]*f[6]//2 for f in hit)
    if locked_outer:
        assert total==0
    if total%2:
        counts['odd_target_sum']+=1
        assert len(hit)==2 and all(f[1] not in sink for f in hit)
        assert sorted(abs(f[5]) for f in hit)==[0,2]
        ordinary_faces=[f for f in faces if f[0]==2]
        target_ordinary=[f for f in ordinary_faces if f[2]==focus]
        assert any(abs(f[5])==2 for f in target_ordinary), (faces,sink,focus)
        assert len(ordinary_faces)==2
        if hit[0][3]==hit[1][3]:
            assert len(target_ordinary)==2 and sum(bool(f[5]) for f in target_ordinary)==1
            counts['odd_same_exterior_edge']+=1
        else:
            assert len(target_ordinary)==1
            assert len(set(hit[0][4])&set(hit[1][4]))==1
            counts['odd_same_target_edge']+=1



def local():
    counts=Counter()
    for unsigned in colors():
        for sig in product((-1,1),repeat=sum(bool(x) for x in unsigned)):
            signs=iter(sig)
            edges=tuple(x*next(signs) if x else 0 for x in unsigned)
            faces=classify(edges)
            if faces is None:
                continue
            for mask in range(1,1<<max(unsigned)):
                sink={v+1 for v in range(max(unsigned)) if mask&(1<<v)}
                for focus in sink:
                    for mode in [False,True]:
                        check(faces,sink,focus,mode,counts)
    return dict(counts)


def det3(a,b,c):
    return a[0]*(b[1]*c[2]-b[2]*c[1])-b[0]*(a[1]*c[2]-a[2]*c[1])+c[0]*(a[1]*b[2]-a[2]*b[1])


def det4(columns):
    return sum((-1)**k*row[0]*det3(*(x[1:] for i,x in enumerate(columns) if i!=k))
               for k,row in enumerate(columns))


def terminal_cuts():
    # Upper four rows: a,b,p,j. The last column list element has old boundary 0.
    top=[(0,0,1,2),(0,0,1,-2),(1,0,0,2),(1,0,0,-2),
         (0,0,2,1),(0,0,-2,1),(0,1,2,0),(0,1,-2,0),
         (1,0,0,0),(0,1,0,0),(0,0,0,0)]
    cof=[]
    for ids in combinations(range(len(top)),5):
        c=[top[i] for i in ids]
        cof.append((ids,[(-1)**k*det4(c[:k]+c[k+1:]) for k in range(5)]))
    counts=Counter()
    exceptional=[]
    for isolated in range(4):
        x,y,z,w=(int(i==isolated) for i in range(4))
        for h,u in product((0,1),(-1,0,1)):
            delta=[x+y,-z-w,x+z,-y-w,h,h,0,0,u,0,1]
            ok=any(abs(sum(delta[i]*v for i,v in zip(ids,vals)))==1 for ids,vals in cof)
            counts['all_cases']+=1
            if ok:
                counts['unit_found']+=1
            else:
                exceptional.append((isolated,h,u))
                assert h==0 and u==(-1 if isolated in (0,2) else 1)
    return dict(counts=counts,exceptional=exceptional)


if __name__=='__main__':
    print(json.dumps(dict(local=local(),terminal_cuts=terminal_cuts()),indent=2))
