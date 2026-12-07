"""Check the boundary map tree and globally feasible price fills in both flags."""
import json
from fractions import Fraction
from verify_all_interpolation_hulls import read, members, host_map, adjacent

def verify(flag):
    p=read('sharp-joins-'+str(flag)+'.json')
    W=p['extremeRays']; sites=p['sites']
    I=[3,4,5,8,10]
    assert all(not adjacent(i,j) for i in I for j in I)
    def mass(v,classes):
        return Fraction(sum(v[sites.index(j)] for j in classes),sum(v))
    def price(v,j):
        return mass(v,[s for s in I if adjacent(s,j)])
    def independent(C):
        return all(not adjacent(i,j) for i in C for j in C)
    if flag==2:
        sets=[[1,2,12],[1,2,14],[1,12],[1,14],[6,12],[6,14]]
    else:
        sets=[[2,12],[2,14],[6,12],[6,14]]
    assert all(independent(C) for C in sets)
    boundary=[]
    for i,v in enumerate(W):
        a=mass(v,I); r=Fraction(1,2)-a; t=Fraction(2,5)-a
        assert r>0 and t>=0
        if t==0: boundary.append(i)
        assert all(mass(v,C)>=r for C in sets)
        assert mass(v,[2])<=r
        assert price(v,12)+price(v,14)==a
        assert price(v,1)+price(v,6)==a
        assert price(v,2)+price(v,6)==a-mass(v,[4])
        assert price(v,1)==price(v,2)+mass(v,[4])
        assert price(v,12)>=Fraction(1,5)-2*t and price(v,14)>=Fraction(1,5)-2*t
        if flag==2:
            assert price(v,6)>=Fraction(1,5)-2*t
            assert max(price(v,1),price(v,12),price(v,14))<=Fraction(1,5)+t
        else:
            assert mass(v,[6])<=r
    splits=[]; homs=[]
    def branch(rows,stage):
        if not rows:return
        occupied=tuple(s for s in sites if any(W[i][sites.index(s)] for i in rows))
        phi=host_map(occupied)
        if phi is not None:
            homs.append({'rayCount':len(rows),'mask':sum(1<<s for s in occupied),'map':[phi[s] for s in occupied]})
            return
        if flag==2:
            assert stage==0
            J,j=[1,2,12],2
        elif stage==0:
            J,j=[2,12],2
        else:
            assert stage==1
            J,j=[6,12],6
        assert independent(J)
        assert all(mass(W[i],J)>=Fraction(1,10) for i in rows)
        assert all(price(W[i],k)<=Fraction(1,5) for i in rows for k in J)
        zero=[i for i in rows if mass(W[i],[j])==0]
        tie=[i for i in rows if price(W[i],j)==Fraction(1,5)]
        assert len(zero)<len(rows) and len(tie)<len(rows)
        splits.append({'J':J,'j':j,'rays':len(rows),'zero':len(zero),'tie':len(tie)})
        branch(zero,stage+1);branch(tie,stage+1)
    branch(boundary,0)
    return {'flag':flag,'allRays':len(W),'thresholdRays':len(boundary),'globallyIndependentFills':sets,'boundarySplits':splits,'homomorphismLeaves':homs}
if __name__=='__main__':
    print(json.dumps([verify(2),verify(34)],indent=2))
