"""Check the physical height census, projection bounds, transfer margin and two ambient radii."""
import json,subprocess,sys
from pathlib import Path
from fractions import Fraction as F
here=Path(__file__).resolve().parent
expected=json.loads((here/'heights-and-radii.json').read_bytes())
sys.path.insert(0,str(here.parents[1]/'physical-degree-census'))
from physical_degree import intersect
chart=json.loads(subprocess.check_output(['node',here/'price-heights.mjs','rows']))
base=chart['base']
n=len(base[0])
simplex=[[int(i==j) for j in range(n)] for i in range(n)]
assert n==12 and all(v in base for v in simplex) and len(chart['cuts'])==94
initial=intersect(simplex,simplex,[v for v in base if v not in simplex])
rows=[]
for index,guards in enumerate(chart['cuts']):
    ray_list=intersect(initial,base,guards)
    assert ray_list
    rows.append([index,len(ray_list),max(map(sum,ray_list))])
    assert rows[-1]==expected['heights'][index]
    if (index+1)%10==0:
        print('Regenerated original signed regions',index+1,flush=True)
assert expected['heights']==rows and [x[0] for x in rows]==list(range(94))
for name,ids in [('all',range(94)),('three_residual',[7,85,87])]:
 H=max(rows[i][2]for i in ids)
 h0=(43236*H*H+3).bit_length()
 h1=4*(h0+3);h2=16*(h1+7);k=h2+1+(50*H*H-1).bit_length()
 assert expected[name]==dict(mass=H,log_norm_in=h0,projection_heights=[h1,h2],radius_exponent=k)
 assert 43236*H*H+4<=2**h0 and 50*H*H<=2**(k-h2-1)
 assert F(1,2**k)<F(1,6)-F(19,115)
 print(name,'maximum primitive mass',H,'TV radius 2^(-'+str(k)+')')
d=1;exponents=[]
for j in range(11):exponents.append(d);d=1+2*d
assert sum(exponents)==4083 and 20*(1<<4105)<1<<4110
print('whole-region ambient TV radius 2^(-2^4111)')
