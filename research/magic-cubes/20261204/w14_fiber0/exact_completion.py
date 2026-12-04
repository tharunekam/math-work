"""Independently reconstruct the ordered weighted pivot and test all residual cubes."""
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import sys, json
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'w14_constructive'))
from weighted_completion_verify import add,mul,rc,cl
sys.path.insert(0,str(here.parent/'root'))
from verify_cube_witness import verify
rows=(here/'weighted_model.tsv').read_text().splitlines();d=int(rows[0])
p0,p1,p2,*kernel=[tuple(map(Q,l.split())) for l in rows[1:]]
low=list(map(Q,[3735,6399,11455]));high=list(map(Q,[35970,36024,36340]))
assert len({h**3-l**3 for l,h in zip(low,high)})==1
v=(low[2]**3-low[1]**3)/(low[2]**3-low[0]**3)
assert all((P[1]+4*d)/(8*d)==v*V[0]**3/V[1]**3 for P,V in zip((p0,p1,p2),([Q(1)]*3,low,high)))
D=v*(1-v);assert rc(D/d)
assert all(rc((P[1]+4*d)/(p0[1]+4*d)) for P in (p1,p2))
assert all(rc(P[1]+4*d) for P in kernel)
signed=[cl(p0[1]+4*d),cl(Q(8*d))]
assert all(any((i*signed[0].get(p,0)+j*signed[1].get(p,0))%3 for p in set(signed[0])|set(signed[1])) for i,j in product(range(3),repeat=2) if i or j)
print('pivot, torsion independent 3-descent classes',signed)
assert kernel[:3]==[add(p1,mul(p0,-1)),add(p2,mul(p0,-1)),mul(p0,3)]
for line in (here/'cube_candidates.tsv').read_text().splitlines():
 c=list(map(int,line.split()));P=p0
 for n,G in zip(c,kernel,strict=True):P=add(P,mul(G,n))
 if P is None:print(c,'infinity');continue
 u=(P[1]+4*d)/(8*d);a=rc(u/v);b=rc((1-u)/(1-v))
 if a is None or b is None:print(c,'failed descent cubes');continue
 if a==1:print(c,'old pivot');continue
 r=rc((low[1]**3-low[0]**3)/(1-a**3))
 if r is None:print(c,'failed remaining cube');continue
 third=[a*r,r,b*r]; assert all(w**3-low[i]**3==third[0]**3-low[0]**3 for i,w in enumerate(third))
 print(c,'third column',list(map(str,third)))
 if min(third)<=0 or len(set(third+low+high))!=9:continue
 raw={'kind':'additive_roots','roots':list(map(list,zip(map(str,low),map(str,high),map(str,third))))}
 print('FULL VERIFIED WITNESS',verify(raw));(here/'verified_witness.json').write_text(json.dumps(raw)+'\n')
