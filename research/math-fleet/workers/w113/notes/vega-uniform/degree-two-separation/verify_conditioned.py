"""Exact barycentrically conditioned sparse-half certificate on an index-two degree polytope."""
from fractions import Fraction as Q
from itertools import combinations,combinations_with_replacement
from math import comb,lcm
from pathlib import Path
import argparse,hashlib,json
from vega_degree_vertices import degree_vertices

ROWS=(300,312,593,579,1158,3139,4268,2384,4739,3340,4656,4768,3392)

def run(packet):
    data=json.loads(packet.read_bytes())
    k=data.get('degree',3)
    vs=[i for i in range(13) if i not in data['deleted']]
    w,rho=degree_vertices(ROWS,vs,Q(1,3))
    assert w==[tuple(Q(x) for x in row) for row in data['vertices']]
    n,m=len(vs),len(w)
    D=lcm(2,*(x.denominator for v in w for x in v))
    cap=[[int(x*D) for x in v] for v in w]
    nbr=[[j for j,v in enumerate(vs) if ROWS[u]>>v&1] for u in vs]
    anchors=list(combinations_with_replacement(range(m),k-2))
    assert len(anchors)==len(data['blocks'])
    lookup={a:i for i,a in enumerate(anchors)}
    powers=[];den=None;counts=[];records=set()
    for block in data['blocks']:
        total=sum(a for a,_ in block)
        assert total>0 and (den is None or den==total)
        den=total
        mat=[[0]*m for _ in range(m)]
        for p,o in block:
            assert type(p)==int and p>0 and sorted(o)==list(range(n))
            key=tuple(o);records.add(key)
            halves=[]
            for v in cap:
                x=[0]*n;r=D//2
                for j in o:
                    x[j]=min(v[j],r);r-=x[j]
                assert r==0 and sum(x)==D//2 and all(0<=a<=b for a,b in zip(x,v))
                halves.append(x)
            for i,x in enumerate(halves):
                y=[sum(x[j] for j in ne) for ne in nbr]
                for j in range(i,m):
                    z=sum(a*b for a,b in zip(y,halves[j]))
                    mat[i][j]+=p*z
                    if i!=j:mat[j][i]+=p*z
        powers.append(mat); counts.append(len(block))
    pairs=list(combinations(range(k),2))
    high=(-1,())
    tested=0
    for t in combinations_with_replacement(range(m),k):
        z=0
        for e,f in pairs:
            a=tuple(t[j] for j in range(k) if j!=e and j!=f)
            z+=powers[lookup[a]][t[e]][t[f]]
        high=max(high,(z,t))
        tested+=1
    assert tested==comb(m+k-1,k)
    bound=Q(high[0],len(pairs)*2*den*D**2)
    assert bound<Q(1,50)
    return dict(deleted=data['deleted'],vertices=m,barycentric_degree=k,
        conditional_distributions=len(anchors),positive_weighted_orders=sum(counts),
        distinct_physical_orders=len(records),distribution_denominator=den,capacity_units_per_mass=D,
        rational_controls=tested,worst_barycentric_multiset=high[1],unordered_upper=str(bound),
        strict_gap=str(Q(1,50)-bound),packet_sha256=hashlib.sha256(packet.read_bytes()).hexdigest(),
        vertex_enumerator_sha256=hashlib.sha256((Path(__file__).parent/'vega_degree_vertices.py').read_bytes()).hexdigest())

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('packets',nargs='+',type=Path)
    print(json.dumps([run(q) for q in p.parse_args().packets],indent=2,sort_keys=True))
