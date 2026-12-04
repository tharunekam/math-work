"""Verify branch geometry and all coarse matrix and norm bounds over Q."""
import argparse
from fractions import Fraction as Q
import json
from math import comb
from pathlib import Path

CENTERS={
    4:[(-66040,0),(-21136,0),(-4577,6912),(12609,2792)],
    6:[(-103565,0),(-20144,0),(-4864,8104),(13385,3745)],
    12:[(-211849,0),(-20211,0),(-5410,10314),(14773,5452)]
}
def mul(s,t):
    return (s[0]*t[0]-s[1]*t[1],s[0]*t[1]+s[1]*t[0])

def branch_check(r):
    radius=Q(1,1000)
    f=[9*r*r,16*r,0,-50*r,0,16*r,9]
    cs=[(Q(x,10000),Q(y,10000)) for x,y in CENTERS[r]]
    cs+= [(x,-y) for x,y in cs if y>0]
    for i,c in enumerate(cs):
        power=[(Q(1),Q(0))]
        for _ in range(6):power.append(mul(power[-1],c))
        def coeff(k):
            return tuple(sum(f[j]*comb(j,k)*power[j-k][a] for j in range(k,7)) for a in (0,1))
        error=sum(sum(abs(v) for v in coeff(k))*radius**k for k in (0,2,3,4,5,6))
        assert max(abs(v) for v in coeff(1))*radius>error
        for d in cs[:i]:assert max(abs(c[j]-d[j]) for j in (0,1))>2*radius
    # Each rectangular boundary stays strictly away from all closed root disks.
    for cross in (False,True):
        left=Q(-9,4) if cross else Q(-5,2)
        lower=Q(-1,6) if cross else Q(-1,8)
        high1=Q(11,8) if cross else Q(5,4)
        high2={4:Q(1,2),6:Q(5,8),12:Q(3,4)}[r]+(Q(1,16) if cross else 0)
        rectangles=[(Q(1,4) if cross else 0,high1,{1,2}),
                    (Q(9,4) if cross else 2,high2,{1,3}),(-2,-lower,{1})]
        for right,top,expected in rectangles:
            actual=set()
            for i,(x,y) in enumerate(cs):
                if left<x-radius and x+radius<right and lower<y-radius and y+radius<top:
                    actual.add(i)
                else:assert x+radius<left or right<x-radius or y+radius<lower or top<y-radius
            assert actual==expected

def number_bounds(path):
    d=json.loads(Path(path).read_text())
    scale=10**d.pop('denominator_power_of_ten')
    return {k:[[(Q(int(x),scale),Q(int(y),scale)) for x,y in row] for row in a]
            for k,a in d.items()}

def check(r):
    branch_check(r)
    t=[-1,1,-2,2]+([Q(-1,2)] if r!=4 else [])
    z={4:[15,9,12,36],6:[21,15,6,42,Q(141,8)],12:[39,33,12,60,Q(285,8)]}[r]
    assert all(y>0 and y*y==9*x**6+16*r*x**5-50*r*x**3+16*r*x+9*r*r for x,y in zip(t,z,strict=True))
    d=number_bounds(f'r{r}/periods512.json')
    def mag(v):return max(map(abs,v))
    P=d['real_period_columns']
    I=d['inverse_real_period_matrix']
    M=d['canonical_2theta_hermitian_matrix']
    logs=d['two_point_logs_rows']
    vectors=logs+list(zip(*P))
    assert all(len(row)==2 for row in vectors) and len(vectors)==(8 if r==4 else 9)
    assert all(v[0]<=v[1] and v[1]-v[0]<=Q(2,10**512) for a in d.values() for row in a for v in row)
    assert all(P[0][j][0]>0 for j in (0,1))
    assert max(mag(v) for row in vectors for v in row)<Q(3,2)
    assert max(sum(map(mag,row)) for row in P)<2
    assert max(sum(map(mag,row)) for row in I)<5
    for i in (0,1):
        assert M[i][i][0]-mag(M[i][1-i])>7
        assert M[i][i][1]+mag(M[i][1-i])<110
    assert all(sum(mag(row[i])*mag(row[j])*mag(M[i][j]) for i in (0,1) for j in (0,1))<45 for row in vectors)
    return {'ratio':r,'branch_disks':6,'stars_form_integral_basis':True,'coordinate_abs_lt':'3/2',
            'real_period_matrix_row_sum_lt':2,'inverse_period_matrix_row_sum_lt':5,'2theta_eigenvalues':[7,110],
            'fixed_squared_2theta_norms_lt':45}

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('ratio',type=int,choices=(4,6,12))
    print(json.dumps(check(p.parse_args().ratio),indent=2))
