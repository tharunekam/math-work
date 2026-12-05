"""Reconstruct the cubic contacts by Newton interpolation and rational fits by maximal minors."""
import json
from itertools import combinations,combinations_with_replacement,product
from math import comb,prod
from conic_sections import P,Rat,root,mult
from hermite_cubics import setup,polynomial_product,series_at
from rational_interpolation import TYPES
from check_conic import assert_chart

def same_ray(A,B):
    k=next(k for k,p in enumerate(A) if p)
    return len(A)==len(B) and B[k] and all(p*B[k]==q*A[k] for p,q in zip(A,B))

def check_contacts():
    F,xs,jets=setup()
    for x,terms in zip(xs,jets):
        for k in range(len(terms)):
            coefficient=sum((terms[j]*terms[k-j] for j in range(k+1)),start=Rat(0))
            assert not (coefficient-series_at(F,x,k)).n
    path=root/'hermite-cubics.jsonl'
    expected=[v for v in combinations_with_replacement(range(9),4)
                if not any(v.count(j)>1 for j in range(6,9)) and not(len(set(v))==4 and v[-1]<6)]
    packets=list(map(json.loads,path.read_text().splitlines()));assert [tuple(p['nodes']) for p in packets]==expected
    count=0
    for packet in packets:
        nodes=packet['nodes'];indices=sorted(i for i in set(nodes) if i<6)
        signs=[(1,*p) for p in product((1,-1),repeat=len(indices)-1)]
        assert [tuple(r['signs']) for r in packet['rows']]==signs
        for row in packet['rows']:
            sign=dict(zip(indices,row['signs']));q=[Rat(0) for _ in range(4)];Z=[Rat(1)];done={}
            for i in nodes:
                k=done.get(i,0);done[i]=k+1
                desired=sign.get(i,1)*jets[i][k]
                coefficient=(desired-series_at(q,xs[i],k))/series_at(Z,xs[i],k)
                for j,b in enumerate(Z):q[j]+=coefficient*b
                Z=polynomial_product(Z,[-xs[i],Rat(1)])
            A=polynomial_product(q,q)
            for j,p in enumerate(F):A[j]-=p
            H=list(map(P,row['H']));B=polynomial_product([Rat(z) for z in H],Z)
            while A and not A[-1].n:A.pop()
            assert len(A)==len(B)
            k=next(k for k,p in enumerate(A) if p.n)
            assert B[k].n and all(not (p*B[k]-a*A[k]).n for p,a in zip(A,B))
            count+=1
    assert count==888
    return count

def determinant(rows):
    M=[row.copy() for row in rows];n=len(M);sign=1;previous=P([1])
    for k in range(n-1):
        pivot=next((j for j in range(k,n) if M[j][k]),None)
        if pivot is None:return P()
        if pivot!=k:M[pivot],M[k]=M[k],M[pivot];sign=-sign
        a=M[k][k]
        for i in range(k+1,n):
            for j in range(k+1,n):
                value,rem=divmod(a*M[i][j]-M[i][k]*M[k][j],previous)
                assert not rem;M[i][j]=value
        previous=a
    return sign*M[-1][-1]

def check_rational():
    read=lambda n:json.loads((root/n).read_text())
    f=read('five-conic-family.json');assert_chart(f)
    ns=list(map(P,f['inputs']));ys=list(map(P,f['ordinates']))
    A=list(map(P,f['coefficients']));C=P(f['coefficient_denominator']);D=P(f['input_denominator']);E=P(f['ordinate_denominator'])
    surface=[P([1])]
    for a in A:surface=mult(surface,[C*D,a])
    rows=read('rational-interpolation.json')
    exp=[(d,e,ix,(1,*ss)) for d,e in TYPES for ix in combinations(range(6),d+e+1) for ss in product((1,-1),repeat=len(ix)-1)]
    for row,(d,e,ix,signs) in zip(rows,exp):
        assert row['degrees']==[d,e] and row['indices']==list(ix) and row['signs']==list(signs)
        mat=[[E*ns[i]**j for j in range(d+1)]+[-sg*ys[i]*ns[i]**j for j in range(e+1)] for i,sg in zip(ix,signs)]
        vector=[(-1)**j*determinant([a[:j]+a[j+1:] for a in mat]) for j in range(len(ix)+1)]
        g=vector[0]
        for p in vector[1:]:g=g.gcd(p)
        assert g
        num=[v//g for v in vector[:d+1]];den=[v//g for v in vector[d+1:]]
        assert any(den)
        def val(a,z):return sum((p*z**j for j,p in enumerate(a)),start=P())
        assert all(E*val(num,ns[i])==sg*ys[i]*val(den,ns[i]) for i,sg in zip(ix,signs))
        assert (not all(val(den,ns[i]) for i in ix))==row['base_point']
        lhs=[p*(C*D)**3 for p in mult(num,num)];rhs=mult(mult(den,den),surface)
        raw=[((lhs[i] if i<len(lhs) else P())-(rhs[i] if i<len(rhs) else P()))*D**i for i in range(max(len(lhs),len(rhs)))]
        while raw and not raw[-1]:raw.pop()
        H=list(map(P,row['H']));Z=[P([1])]
        for i in ix:Z=mult(Z,[-ns[i],D])
        assert same_ray(raw,mult(H,Z))
        K=list(map(P,row['K']))
        for i in row['known']:
            K=mult(K,[-ns[i],D] if i<6 else [C,A[i-6]])
        assert same_ray(H,K)
    assert len(rows)==len(exp)==456
    return len(rows)
def run():
    result=dict(cubic_contacts=check_contacts(),rational_interpolants=check_rational())
    print(result,flush=True)
    (root/'independent-interpolation-identities.json').write_text(json.dumps(result,separators=(',',':'))+'\n')
if __name__=='__main__':run()
