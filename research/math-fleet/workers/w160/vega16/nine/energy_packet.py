"""Pack the interpolated polices and independently replay their integer bounds.

The replay takes the previously independently certified router as input. Each
binary midpoint split is valid in barycentric coordinates, including a tie:
replace the endpoint with smaller coefficient and double that coefficient.
The retained endpoint gets the difference; all new coefficients sum to one.
"""
import hashlib,json
from fractions import Fraction as F
from itertools import combinations_with_replacement
from math import gcd,lcm
from pathlib import Path

P=Path(__file__).parent
EDGES=((0,6),(0,7),(0,8),(1,5),(1,7),(1,8),(2,4),(2,6),(2,8),(3,4),(3,5),(3,8),(4,7),(5,6))
def direct_halves(w):
    result=set()
    for m in range(512):
        v=[a if m>>i&1 else 0 for i,a in enumerate(w)]
        rem=15-sum(v)
        if rem<0:continue
        for j in range(9):
            if not (m>>j&1) and rem<=w[j]:
                y=v.copy();y[j]=rem
                if sum(2*y[i]*y[k] for i,k in EDGES)<=36:result.add(tuple(16*a for a in y))
    return sorted(result)

def build():
    d=json.loads((P/'router-certificate.json').read_text())
    orig=d['vertices_deci_thirds'];vertices=[[16*a for a in w] for w in orig]
    H=[direct_halves(w) for w in orig]
    direct=json.loads((P/'interpolation-records.json').read_text())
    choices=[];index={};cells=[];incomplete=[]
    def encode(y):
        y=tuple(y)
        if y not in index:index[y]=len(choices);choices.append(y)
        return index[y]
    def leaf(pols):
        coeff=[F(c) for c,ys in pols];den=lcm(*(w.denominator for w in coeff))
        return {'policies':[[int(q*den),[encode(y) for y in ys]] for q,(_,ys) in zip(coeff,pols)]}
    def pack(tree):
        if 'children' in tree:
            return {'edge':tree['edge'],'children':[pack(t) for t in tree['children']]}
        if 'policies' in tree:return leaf(tree['policies'])
        return None
    for j,s in enumerate(d['simplices']):
        if 'policies' in direct.get(str(j),{}):
            cells.append(leaf([(q,[H[k][a] for k,a in zip(s,sel)]) for q,sel in direct[str(j)]['policies']]))
        else:
            q=P/'refined'/f'{j}.json'
            cells.append(pack(json.loads(q.read_text())) if q.exists() else None)
    return {'scale':480,'router_sha256':hashlib.sha256((P/'router-certificate.json').read_bytes()).hexdigest(),
            'halves':choices,'cells':cells}

def replay(d,router):
    assert d['scale']==480 and len(d['cells'])==len(router['simplices'])==190
    bank=d['halves'];scale=480; stats={'simplices':0,'leaves':0,'splits':0,'policies':0,'coefficient_checks':0,'maximum_depth':0,'missing':[]}
    for half in bank:assert len(half)==9 and all(type(v) is int and v>=0 for v in half) and sum(half)==scale//2
    adj=[[sum(y[j] for a,j in EDGES if a==i)+sum(y[j] for j,a in EDGES if a==i) for i in range(9)] for y in bank]
    from functools import cache
    @cache
    def edge(i,j):return sum(x*y for x,y in zip(bank[i],adj[j]))
    def visit(points,node,depth):
        if node is None:return False
        stats['maximum_depth']=max(stats['maximum_depth'],depth)
        if 'children' in node:
            i,j=node['edge'];assert 0<=i<j<9 and len(node['children'])==2
            a,b=points[i],points[j];c=[(x+y)//2 for x,y in zip(a,b)]
            assert all(2*z==x+y for x,y,z in zip(a,b,c))
            p=points.copy();p[j]=c;q=points.copy();q[i]=c;stats['splits']+=1
            l=visit(p,node['children'][0],depth+1);r=visit(q,node['children'][1],depth+1)
            return l and r
        pol=node['policies'];assert pol
        den=0
        for beta,ids in pol:
            assert type(beta) is int and beta>0 and len(ids)==9;den+=beta
            for k,id in enumerate(ids):
                assert type(id) is int and 0<=id<len(bank)
                assert all(x<=y for x,y in zip(bank[id],points[k]))
        for i,j in combinations_with_replacement(range(9),2):
            assert 25*sum(b*edge(p[i],p[j]) for b,p in pol)<=scale**2*den
            stats['coefficient_checks']+=1
        stats['policies']+=len(pol);stats['leaves']+=1;return True
    for j,(s,node) in enumerate(zip(router['simplices'],d['cells'])):
        ps=[[16*x for x in router['vertices_deci_thirds'][i]] for i in s]
        if visit(ps,node,0):stats['simplices']+=1
        else:stats['missing'].append(j)
    stats['distinct_endpoint_halves']=len(bank)
    return stats

if __name__=='__main__':
    packet=build();wire=json.dumps(packet,separators=(',',':')).encode()
    router=json.loads((P/'router-certificate.json').read_text())
    stats=replay(json.loads(wire),router);stats['sha256']=hashlib.sha256(wire).hexdigest()
    (P/'energy-certificate.json').write_bytes(wire)
    (P/'energy-receipt.json').write_text(json.dumps(stats,indent=2)+'\n')
    print(json.dumps(stats))
