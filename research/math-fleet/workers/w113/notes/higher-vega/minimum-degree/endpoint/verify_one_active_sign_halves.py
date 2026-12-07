"""Literal sign-table and exact scalar replay for the one-active half policies."""
import json
from fractions import Fraction as F
from itertools import combinations


def allowed(a,b):
    i,j=int(a[-1]),int(b[-1])
    u,v=a[0],b[0]
    if u=='X' and v=='X':
        return i!=j
    if 'X' in {u,v}:
        return i==j
    return u!=v and (i!=j or i==0)


def main():
    ps=['A0','B0']
    qs=['X1','X2']
    signs={}
    for c in ['A1','B1','A2','B2']:
        i,=[k for k,p in enumerate(ps) if not allowed(c,p)]
        j,=[k for k,q in enumerate(qs) if not allowed(c,q)]
        assert not allowed(c,'X0')
        signs[c]=(i,j)
    assert len(set(signs.values()))==4
    for c,d in combinations(signs,2):
        if signs[c][1]==signs[d][1]:
            assert not allowed(c,d)
    threshold=F(11,450)
    equal=F(11,375)
    assert F(1,72)+threshold/4==F(1,50)
    assert F(1,72)+equal*F(5,24)==F(1,50)
    assert F(6,25)/12==F(1,50) and F(1,6)+F(6,25)>F(2,5)
    print(json.dumps({'corner_zero_edge_signs':signs,'unequal_small_pair_sum':str(threshold),
        'equal_small_pair_sum':str(equal),'matching_selector_upper_J':str(F(6,25)),
        'endpoint_energy':str(F(1,50))},indent=2,sort_keys=True))


if __name__=='__main__':
    main()
