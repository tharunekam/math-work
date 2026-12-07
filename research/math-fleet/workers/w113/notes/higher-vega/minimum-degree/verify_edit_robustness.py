"""Finite certificates for the deletion fold and all numerical margins in the edit theorem."""
from fractions import Fraction as F
import json

def main():
    edges=0
    for i in range(3,66):
        n=3*i-1
        steps={0,i,2*i}
        pos=[0]
        for v in range(1,n):
            pos.append((pos[-1]+int(v-1 not in steps))%(n-3))
        failed=[]
        for v in range(n):
            for d in range(i,2*i):
                u=(v+d)%n
                h=(pos[u]-pos[v])%(n-3)
                if not (i-1<=h<=2*i-3):
                    failed.append((v,u))
                edges+=1
        assert set(failed)=={(1,2*i),(2*i,1)}
    q=F(1,25000000)
    t=576*q
    e=145*q
    eta=20*e/3
    assert (F(2,5)-11*q)**2<=F(4,25)-8*q
    assert F(2,5)-11*q-F(11,30)>F(1,32)
    assert (F(11,30)-t)/(1-t)>F(1,3)
    assert F(1,50)-e>F(120409,6223392)
    assert (F(1,10)-6*eta)/(F(1,5)+3*eta)>F(5,11)
    assert 3476*q<F(1,1000) and 2171*q<F(1,10000)
    assert F(1,15)-F(3,1000)-F(6,100)>0
    print(json.dumps(dict(fold_indices=63,original_directed_edges_tested=edges,
        edit_plus_deficit='1/25000000',positive_overlap=str(F(1,15)-F(3,1000)-F(6,100))),sort_keys=True))
if __name__=='__main__':
    main()
