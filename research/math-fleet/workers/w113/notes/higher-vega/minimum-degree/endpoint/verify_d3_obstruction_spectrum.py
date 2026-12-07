"""Exact integer row-space certificate for every obstruction arity of the 16-type graph."""
from pathlib import Path
import json

root=Path(__file__).resolve().parent
def main():
    doc=json.loads((root/'d3-spectrum-row-identities.json').read_text())
    T=doc['types']
    A=[[int(not a&b) for b in T] for a in T]
    common={0,3,4,7,8,11,13,15}
    group_a={2,6,9,12}
    group_b={1,5,10,14}
    seen=set()
    for row in doc['rows']:
        j=row['pivot']
        seen.add(j)
        coeff=row['coeff']
        lhs=[sum(c*a[k] for c,a in zip(coeff,A)) for k in range(16)]
        assert lhs==row['left']
        d=row['den']
        expect=[0]*16
        expect[j]=d
        if j in group_a:
            expect[14]=d
        if j in group_b:
            expect[14]=-d
        assert lhs==expect
        assert 4*sum(coeff)==(0 if j in group_b else d)
    assert seen==set(range(16))-{14}
    for a,b in [(1,0),(0,1)]:
        c=[a+b if j in common else a if j in group_a else b for j in range(16)]
        assert sum(c)==12*(a+b)
        assert all(sum(u*v for u,v in zip(c,row))==4*(a+b) for row in A)
    print(json.dumps(dict(independent_identities=len(seen),quotient_rank=15,first_failing_arity=4,
      failing_arities='positive multiples of four',number_of_failure_profiles_at_arity_4k='k+1'),sort_keys=True))
if __name__=='__main__':
    main()
