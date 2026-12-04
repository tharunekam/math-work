"""Check every exported clique in the original integers and report strongest examples."""
from pathlib import Path
from fractions import Fraction
from math import gcd
from itertools import combinations
import json
d=Path(__file__).resolve().parent
ps=[2,3,5,7,11,13,17,19,23,29,31,37]
def factors(n,y):
    orig=n;out={}
    for p in ps:
        if p>y:break
        while n%p==0:n//=p;out[p]=out.get(p,0)+1
    assert n==1,(orig,n)
    return out
report=[]
for y in [19,29,37]:
    ts=[list(map(int,l.split()))for l in (d/f'tetra-{y}.tsv').read_text().splitlines()]
    records=[];count={};threshold=None
    for line in (d/f'extension-{y}.tsv').read_text().splitlines():
        i,m,e,z,*x=map(int,line.split());W,*others=ts[i];tetra=others[-4:];A=sorted(tetra+x);assert len(set(A))==len(A)==4+z and all(v>0 for v in A)
        fs=[(a,b,factors(a+b,y),factors((a+b)//gcd(a,b),y))for a,b in combinations(A,2)]
        h=max((p**v for a,b,raw,t in fs for p,v in t.items()),default=1)
        g=gcd(*A);assert g==1
        r=dict(seed_index=i,primitive_base=tetra,W=W,positive_integer_set=A,all_positive_extensions=m,forbidden_extension_pairs=e,Caro_Wei_lower=str(Fraction(m*m,m+2*e)),max_primitive_prime_power=h,original_sum_factorizations=[[a,b,raw]for a,b,raw,_ in fs])
        records.append(r);count[len(A)]=count.get(len(A),0)+1
    strongest=max(records,key=lambda v:(len(v['positive_integer_set']),v['max_primitive_prime_power']))
    denst=max(records,key=lambda v:Fraction(v['Caro_Wei_lower']))
    report.append(dict(y=y,primitive_tetrahedra=len(ts),with_extra=len(records),max_hist_among_extended=count,largest_rigorous_example=strongest,best_density_certificate={k:denst[k]for k in ('seed_index','all_positive_extensions','forbidden_extension_pairs','Caro_Wei_lower')}))
(d/'tetra-checked.json').write_text(json.dumps(report,separators=(',',':'))+'\n')
for r in report:
    e=r['largest_rigorous_example'];print(r['y'],e['W'],e['positive_integer_set'],e['max_primitive_prime_power'],r['best_density_certificate'])
