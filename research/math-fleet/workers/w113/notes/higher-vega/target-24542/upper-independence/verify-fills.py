"""Rebuild the original three regions and verify the physical filling inequalities exactly."""
from pathlib import Path
from fractions import Fraction as F
import json,subprocess,sys
here=Path(__file__).resolve().parent
sites=[1,2,3,4,6,7,8,9,10,11,12,14]
rows={7:([3,4,8,10],[([1,2,12],2,4),([6,11,14],11,3)]),
      85:([6,7,9,11,14],[([1,2,12],1,7),([3,4,8],4,6)]),
      87:([6,7,9,11,14],[([1,2,12],1,7),([3,4,8],4,6)])}
def evaluate(q,A,V,owner,pairs):
    idx={v:i for i,v in enumerate(sites)}
    owner=[idx[v]for v in owner]
    face=0;checks=0;bounds=[]
    for J,j,k in pairs:
        J=[idx[v]for v in J];j=idx[j];k=idx[k]
        assert j in J and k in owner and set(J).isdisjoint(owner)
        assert all(not(A[u]>>v&1)for u in J for v in J)
        assert all(not(A[u]>>v&1)for u in owner for v in owner)
        on=0
        for w in V:
            total=sum(w);a=sum(w[i] for i in owner);r2=total-2*a
            deficit=2*total-5*a
            assert deficit>=0 and r2>0
            on+=int(deficit==0)
            assert 2*sum(w[i] for i in J)>=r2
            for v in J:
                bill=sum(w[i]for i in owner if A[v]>>i&1)
                assert 5*(bill+(w[k] if v==j else 0))<=total+deficit
                checks+=1
        assert on>0;face=on;bounds.append(len(V))
    return {'rays':len(V),'face_rays':face,'independent_fills':len(bounds),'price_comparisons':checks}
if __name__=='__main__':
    report={}
    # The printed seed inequalities agree with the independently regenerated topology census.
    sys.path.insert(0,str(here.parents[1]/'physical-degree-census'))
    from physical_degree import intersect,graph
    chart=json.loads(subprocess.check_output(['node',here.parent/'three-generator-neighborhoods/price-heights.mjs','rows']))
    A=graph(24542);k=len(A);base=chart['base'];assert k==12
    simplex=[[int(i==j)for j in range(k)]for i in range(k)]
    start=intersect(simplex,simplex,[r for r in base if r not in simplex])
    for root,(owner,fills) in rows.items():
        V=intersect(start,base,chart['cuts'][root])
        assert V and len(A)==k
        report[str(root)]=evaluate(root,A,V,owner,fills)
    assert report=={'7':{'rays':1765,'face_rays':216,'independent_fills':2,'price_comparisons':10590},'85':{'rays':1618,'face_rays':100,'independent_fills':2,'price_comparisons':9708},'87':{'rays':2426,'face_rays':278,'independent_fills':2,'price_comparisons':14556}}
    centers=json.loads((here/'inward-centers.json').read_bytes())
    owners=[q for q in range(4096)if all(bool(q>>j&1)==(not(q&A[j]))for j in range(12))]
    assert set(centers)==set(map(str,owners)) and len(owners)==19
    def weight(v,q):return sum(x for j,x in enumerate(v)if q>>j&1)
    for I in owners:
        v=centers[str(I)];assert len(v)==12 and min(v)>0
        mass=sum(v);a=weight(v,I)
        assert 5*a<2*mass and all(weight(v,J)<a for J in owners if J!=I)
        for j in range(12):
            if I>>j&1:continue
            T=I&A[j]
            if T.bit_count()>=2 and (I^T).bit_count()>=2:
                assert 5*weight(v,T)>10*a-3*mass
    assert F(3,10)*3+9*F(1,100)**2<1
    print(json.dumps(report,sort_keys=True))
