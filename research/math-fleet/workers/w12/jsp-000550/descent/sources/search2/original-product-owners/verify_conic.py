"""Verify all contact identities directly, independently of the nullspace construction."""
import hashlib
import json
from pathlib import Path


def indices(total):
    return [(s-j,j) for s in range(total+1) for j in range(s,-1,-1)]


def expand_root(root):
    coeff = [1]
    for offset in range(-2,3):
        new = [0]*(len(coeff)+1)
        for power,value in enumerate(coeff):
            new[power] += (root+offset)*value
            new[power+1] += value
        coeff = new
    return coeff


def main():
    data = json.loads(Path(__file__).with_name('conics.json').read_text())
    rows = data['rows']
    expected = {(a,b,c,d) for a,b in [(1,2),(1,3),(1,4),(1,6),(1,12),(2,3),(3,4)]
                for c in range(-2,3) for d in range(-2,3)}
    actual = {(r['a'],r['b'],r['c'],r['d']) for r in rows}
    assert len(rows)==len(actual)==175 and actual==expected
    maximum=0; identities=0
    for row in rows:
        a,b,c,d=(row[v] for v in ('a','b','c','d'))
        H,U=row['h'],row['u']; fx,fy=expand_root(c),expand_root(d)
        assert any(H) and len(H)==6 and len(U)==10 and fx[0]==fy[0]==0
        orig = dict(zip(indices(2), H, strict=True)); mult = dict(zip(indices(3),U,strict=True))
        for i,j in indices(4):
            first = sum(mult.get((i,j-h),0)*fy[h] for h in range(j+1))
            second = sum(mult.get((i-h,j),0)*fx[h] for h in range(i+1))
            assert orig.get((i,j),0)==a*first-b*second
            identities+=1
        maximum=max(maximum,sum(abs(v) for v in H))
    rhs = hashlib.sha256(json.dumps(rows,separators=(',',':')).encode()).hexdigest()
    assert rhs==data['rows_sha256'] and maximum==data['max_conic_l1']<10**14
    assert 9*10**14<10**15 and 9*4*10**15<10**17
    assert 9*(10**17)**4<10**69 and (2+6*4)*10**15<10**17
    assert (288*1000)**2<10**11 and 10**11 < 10**17
    print(json.dumps({'grid_nodes_verified':len(actual),'integer_coefficient_equalities':identities,
                      'maximum_conic_l1':maximum,'data_sha256':rhs},indent=2))


if __name__=='__main__':
    main()
