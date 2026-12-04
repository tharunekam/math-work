"""Independently realize and compose the eight integer correspondences on all 45 columns."""
import hashlib
import itertools
import json
from pathlib import Path

HERE=Path(__file__).resolve().parent
CERT=HERE.parents[1]/'general/ratio2/norm_relations.json'
G=list(itertools.permutations(range(6)))
PAIR=(0,1)
MATCHING=((0,1),(2,3),(4,5))
X0=(PAIR,((2,3),(4,5)))


def image(p,v):
    if isinstance(v,int):
        return p[v]
    return tuple(sorted(image(p,z) for z in v))


def marked(p,base):
    pair,others=base
    return image(p,pair),image(p,others)


def orbit(base,action):
    return list(dict.fromkeys(action(g,base) for g in G))


def indexing(domain):
    return {v:i for i,v in enumerate(domain)}


def rels(A,B,actA,actB):
    """All binary orbital relations. Map each source point to a set of target indices."""
    aidx,bidx=indexing(A),indexing(B)
    remaining=set(range(len(B)))
    out=[]
    while remaining:
        b=B[min(remaining)]
        groups=[set() for _ in A]
        for g in G:
            groups[aidx[actA(g,A[0])]].add(bidx[actB(g,b)])
        remaining-=groups[0]
        assert all(len(gg)==len(groups[0]) for gg in groups)
        out.append(groups)
    return out


def det(mat):
    a=[v[:] for v in mat]
    d=1
    s=1
    for k in range(len(a)-1):
        j=next((j for j in range(k,len(a)) if a[j][k]),None)
        if j is None:
            return 0
        if j!=k:
            a[j],a[k]=a[k],a[j]
            s=-s
        pivot=a[k][k]
        for i in range(k+1,len(a)):
            first=a[i][k]
            for h in range(k+1,len(a)):
                num=a[i][h]*pivot-first*a[k][h]
                assert num%d==0
                a[i][h]=num//d
        d=pivot
    return s*a[-1][-1]


def main():
    x=orbit(X0,marked)
    assert len(x)==45
    matches=orbit(MATCHING,image)
    # K6 has six one-factorizations, equivalent to its outer S6 point set.
    fac=next(tuple(sorted(m)) for m in itertools.combinations(matches,5)
             if len({d for b in m for d in b})==15)
    assert len(orbit(fac,image))==6
    data=json.loads(CERT.read_text())
    objs={'S6':((),image),'point 0':(0,image),'pair 0':(PAIR,image),
          'matching 0':(MATCHING,image),'outer point 0':(fac,image),
          'outer point 0 & point 0':((fac,0),lambda g,b:(image(g,b[0]),g[b[1]]))}
    total=[[0]*45 for _ in x]
    witness=[]
    for name,degree,old_u,old_v,first in data['witness']:
        y0,ay=objs[name]
        y=orbit(y0,ay)
        assert len(y)==degree
        first_to_y=rels(x,y,marked,ay)
        then_to_x=rels(y,x,ay,marked)
        found=None
        for iu,A in enumerate(first_to_y):
            for iv,B in enumerate(then_to_x):
                z=0
                for k in A[0]:
                    for j in B[k]:
                        z^=1<<j
                if z==first and found is None:
                    found=(iu,iv,A,B)
        assert found is not None
        iu,iv,A,B=found
        for src in range(45):
            for k in A[src]:
                for dst in B[k]:
                    total[dst][src]+=1
        witness.append({'field':name,'degree':degree,'first_orbit':iu,'second_orbit':iv,
                        'out_degrees':[len(A[0]),len(B[0])],'first_column_mod2':first})
    assert all(total[i][j]%2==int(i==j) for i in range(45) for j in range(45))
    idx=indexing(x)
    for k in range(5):
        adj=list(range(6))
        adj[k],adj[k+1]=adj[k+1],adj[k]
        perm=[idx[marked(adj,v)] for v in x]
        assert all(total[perm[i]][perm[j]]==total[i][j] for i in range(45) for j in range(45))
    od=det(total)
    assert od%2
    print(json.dumps({'inputs':{f.name:hashlib.sha256(f.read_bytes()).hexdigest() for f in (CERT,Path(__file__))},
          'standard_matching':X0,'outer_base_point':fac,'witness':witness,
          'integer_endomorphism_first_column':[v[0] for v in total],
          'entries_minmax':[min(map(min,total)),max(map(max,total))],
          'full_integer_matrix_sha256':hashlib.sha256(json.dumps(total,separators=(',',':')).encode()).hexdigest(),
          'determinant':od,'mod2_identity_columns':45,'checked_equivariance_with_adjacent_transpositions':5},indent=2))


if __name__=='__main__':
    main()
