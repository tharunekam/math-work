"""Verify root isolations, rectangle contents, integral subgroup indices and real enclosures."""
import ast
import itertools
import json
import sys
from fractions import Fraction as F
from math import comb
from pathlib import Path
sys.set_int_max_str_digits(0)
here=Path(__file__).resolve().parent
centers={3:[(-4529,0),(-2341,0),(-439,611),(1207,215)],43:[(-1849,1307),(-390,399),(1054,50)]}

def mul(z,w):
    return z[0]*w[0]-z[1]*w[1],z[0]*w[1]+z[1]*w[0]

def check_chart(case):
    a,b=(1,3) if case==3 else (3,4)
    f=[9*b*b,16*a*b,0,-50*a*b,0,16*a*b,9*a*a]
    rad=F(1,200)
    cs=[(F(x,1000),F(y,1000))for x,y in centers[case]]
    cs += [(x,-y) for x,y in cs if y]
    for i,c in enumerate(cs):
        pw=[(1,0)]
        for _ in range(6):pw.append(mul(pw[-1],c))
        coeff=[tuple(sum(f[j]*comb(j,k)*pw[j-k][l] for j in range(k,7))for l in (0,1))for k in range(7)]
        assert rad*max(map(abs,coeff[1]))>sum(sum(map(abs,coeff[k]))*rad**k for k in (0,2,3,4,5,6))
        assert all(max(abs(c[j]-w[j]) for j in (0,1))>2*rad for w in cs[:i])
    if case==3:
        rects=[]
        for alt in [False,True]:
            l=F(-21,8) if alt else F(-5,2)
            low=F(-1,6) if alt else F(-1,8)
            rects.extend([(l,F(1,4) if alt else 0,low,F(11,8) if alt else F(5,4),{1,2}),
                          (l,F(9,4) if alt else 2,low,F(7,16) if alt else F(3,8),{1,3}),
                          (l,-2,low,-low,{1})])
    else:
        rects=[(-3,0,0,F(3,2),{0,1}),(-1,2,0,1,{1,2}),
               (F(-13,4),F(1,4),0,F(7,4),{0,1}),(F(-5,4),F(7,4),0,F(9,8),{1,2})]
    for l,r,d,u,expect in rects:
        got=set()
        for i,(x,y) in enumerate(cs):
            if l<x-rad and x+rad<r and d<y-rad and y+rad<u:got.add(i)
            else:assert x+rad<l or x-rad>r or y+rad<d or y-rad>u
        assert got==expect
    return len(rects)

def determinant(M):
    return sum((-1)**sum(p[i]>p[j]for i in range(4)for j in range(i+1,4))*M[0][p[0]]*M[1][p[1]]*M[2][p[2]]*M[3][p[3]] for p in itertools.permutations(range(4)))

def interval_data(path):
    d=json.loads(path.read_text());den=10**d.pop('denominator_power_of_ten')
    return {k:[[(F(int(x),den),F(int(y),den))for x,y in row]for row in tab]for k,tab in d.items()}

def run(case):
    rects=check_chart(case)
    rec=(here/f'magma{case}.txt').read_text()
    assert 'GROUP [ 0, 0, 0, 0 ]' in rec and 'FLAGS true true' in rec and 'INDEX 1' in rec
    allrows=ast.literal_eval(rec.split('COORDS ')[1].split('INDEX')[0])
    trace=ast.literal_eval(rec.split('TRACE ')[1].splitlines()[0])
    assert any(x%5 for x in trace)
    rows=allrows[:4] if case==43 else allrows[:3]+[allrows[-1]]
    inde=determinant(rows);assert inde==(3 if case==43 else -1)
    p=here/f'r{case}';low=interval_data(p/'periods512.json')
    nd=18000 if case==43 else 12000
    high=interval_data(p/f'periods{nd}.json')
    count=0
    for k,tab in high.items():
        for fullrow,indrow in zip(tab,low[k],strict=True):
            for (u,v),(x,y) in zip(fullrow,indrow,strict=True):
                assert x<=u<=v<=y and v-u<=F(2,10**nd)
                count+=1
    def mag(pair):return max(map(abs,pair))
    vectors=low['two_point_logs_rows']+list(zip(*low['real_period_columns']))
    assert max(mag(x)for row in vectors for x in row)<2
    assert max(sum(map(mag,row))for row in low['inverse_real_period_matrix'])<3
    M=low['canonical_2theta_hermitian_matrix']
    assert max(sum(map(mag,row))for row in M)<35
    assert all(M[i][i][0]>mag(M[i][1-i])for i in (0,1))
    return dict(case=case,root_disks=6,rational_rectangles=rects,full_group_rank=4,
                selected_signed_determinant=inde,trace_full_coordinates=trace,
                high_decimal_places=nd,components_nested_in_independent_512_places=count,
                log_abs_lt=2,inverse_period_row_bound=3,metric_upper_eigenbound=35)
if __name__=='__main__':print(json.dumps([run(c)for c in [3,43]],indent=2))
