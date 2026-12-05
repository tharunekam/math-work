"""Verify a complete affine-selector proof for one strengthened H1 cell."""
import hashlib,json,sys
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement as cwr
from pathlib import Path
E={(0,2),(0,3),(1,3),(1,4),(2,4),(0,5),(0,8),(1,5),(1,8),(2,6),(2,9),(3,6),(3,9),(4,7),(4,10),(5,6),(6,7),(7,8),(8,9),(9,10),(5,10),(5,11),(7,11),(9,11),(11,12),(6,12),(8,12),(10,12)}
n=13
V=range(n)
def independent(m):return not any(m>>a&1 and m>>b&1 for a,b in E)
def base():
    sets=[m for m in range(1<<n) if independent(m) and all(m>>j&1 or not independent(m|1<<j) for j in V)]
    return [[int(i==j) for i in V] for j in V]+[[2-5*(m>>i&1) for i in V] for m in sets]+[[int(i==a)-int(i==b) for i in V] for a,b in [(5,6),(5,8),(8,9)]]+[[-1]*5+[1]*8]
def cellforms(c):
    out=[];boost=[]
    for (a,b),flag in zip([p for p in combinations(range(5),2) if p not in E],format(c,'05b')):
        pair={a,b};support=pair|{j for j in range(5,13) if (a,j) not in E and (b,j) not in E}
        h=[50*int(i in pair)-11 for i in V]
        if flag=='0':out.append([-t for t in h])
        else:out.append([1-2*int(i in support) for i in V]);boost.append(h)
    return out+boost
def check(file):
    packet=json.loads(file.read_bytes());code=packet['cell'];assert 0<=code<32
    assert cellforms(code)==packet['rows']
    bins=base();mon=list(cwr(V,2));nodes={v['id']:v for v in packet['nodes']};assert len(nodes)==len(packet['nodes'])
    visited=set();counts=[]
    def product(a,b):
        return [a[i]*b[j]+(a[j]*b[i] if i!=j else 0) for i,j in mon]
    one=product([1]*n,[1]*n)
    def walk(i,rows):
        assert i not in visited;visited.add(i);node=nodes[i]
        if node['kind']=='split':
            row=node['coefficients'];assert len(row)==n and all(type(x)==int for x in row)
            for name,sign in [('nonnegative',1),('negative',-1)]:
                new=[sign*x for x in row]
                walk(node[name],rows if new in rows[len(bins):] else rows+[new])
            return
        assert node['kind']=='affine';cert=node['certificate'];policies=cert['policies'];assert policies
        lhs=[F(0)]*len(mon);rhs=lhs.copy()
        for p in policies:
            A=p['coefficients'];D=p['denominator'];t=p['numerator']
            assert len(A)==n and all(len(row)==n for row in A) and type(D)==type(t)==int and min(D,t)>0
            assert all(2*sum(A[i][j] for i in V)==D for j in V)
            ids=p['row_capacity_identities'];assert len(ids)==n
            for k,identity in enumerate(ids):
                assert len(identity)==2
                for identityPart,target in zip(identity,[A[k],[D*int(k==j)-A[k][j] for j in V]]):
                    assert all(type(a)==int and 0<=a<len(rows) and F(q)>=0 for a,q in identityPart)
                    assert [sum(F(q)*rows[a][j] for a,q in identityPart) for j in V]==target
            score=[0]*len(mon)
            for u,v in E:
                arr=product(A[u],A[v]);score=[x+2*y for x,y in zip(score,arr)]
            lhs=[x+t*(y-F(25*z,D**2)) for x,y,z in zip(lhs,one,score)]
        for term in cert['nonnegative_terms']:
            k=term['kind'];t=term['numerator'];assert type(t)==int and t>0
            if k=='linear_product':
                a,b=term['indices'];assert min(a,b)>=0 and max(a,b)<len(rows)
                v=product(rows[a],rows[b])
            elif k=='square':
                a=list(map(F,term['linear_coefficients']));assert len(a)==n;v=product(a,a)
            else:
                assert k=='density';v=[50*int((u,v) in E)-4*z for (u,v),z in zip(mon,one)]
            rhs=[x+t*y for x,y in zip(rhs,v)]
        assert all(x>=y for x,y in zip(lhs,rhs))
        counts.append({'leaf':i,'policies':len(policies),'verified_quadratic_coefficients':len(mon)})
    walk(packet['root'],bins+packet['rows'])
    assert visited==set(nodes)
    return {'cell':code,'sha256':hashlib.sha256(file.read_bytes()).hexdigest(),'leaves':counts,'coverage':'exhaustive within this strengthened cell'}
if __name__=='__main__':
    print(json.dumps(check(Path(sys.argv[1])),indent=2))
