from fractions import Fraction as F
from itertools import permutations
from math import gcd,isqrt,prod
from pathlib import Path
import hashlib,json
from rectangle import scan
from enumerate import A,factors
d=Path(__file__).resolve().parent
first=(d/'groups-10m.tsv').read_bytes();assert first==(d/'independent-10m.tsv').read_bytes()
assert first==(d/'groups-1m.tsv').read_bytes()
out={}
r=json.loads((d/'paired-10m.json').read_bytes());assert len(r['pairs'])==1
one=r['pairs'][0];x,y=one['x'],one['y'];assert(x,y)==(114,664)
assert A(x)%23==A(y)%23==0 and A(x)%529 and A(y)%529
out['local_obstruction']={'p':23,'Ax':A(x),'Ay':A(y),'require_c_mod23':[-pow(x,-1,23)%23,-pow(y,-1,23)%23]}
# Recover divisors directly by trial division through sqrt(D).
D=one['D'];ds=[u for u in range(1,isqrt(D)+1) if D%u==0]
assert len(ds)*2-int(isqrt(D)**2==D)==one['divisors']
out['divisor_pairs_checked_independently']=len(ds)
R=[F(0),F(-1),-F(1,8)];maps=set()
for a,b in permutations(R,2):
    for c,e in permutations(R,2):
        m=(e-c)/(b-a);q=c-a*m
        if m>1:maps.add((str(m),str(q)))
assert maps=={('8','0'),('8/7','1/7'),('7','-1/8')}
out['aligned_affine_maps_with_m_gt_1']=sorted(maps)
seeds=[(isqrt(225+14*v*v),v) for v in range(60) if isqrt(225+14*v*v)**2==225+14*v*v]
assert seeds==[(15,0),(27,6),(69,18)]
assert all(L%7!=6 or M%4!=0 for L,M in seeds)
out['reduced_norm_225_seeds']=seeds
# Independent direct integer-square tests on a full small rectangle, no CF.
for sx,sy in [(25,1500),(160,800),(300,1500)]:
    cf=scan(sx,sy);found=[]
    for i in range(1,sx+1):
        d0=prod(p for p,e in factors(i*A(i)).items() if e%2)
        for j in range(i+1,sy+1):
            v=d0*j*A(j)
            if isqrt(v)**2==v:found.append((i,j,d0))
    assert sorted(found)==sorted(map(tuple,cf['hits']))
    out.setdefault('direct_rectangle_controls',[]).append([sx,sy,len(found)])
out['full_box_independent_match_sha256']=hashlib.sha256(first).hexdigest()
out['full_box_n']=10**7
a=json.loads((d/'rectangle-1000.json').read_bytes())
assert int(a['Y'])==10**80 and a['X']==1000 and sorted(a['hits'])==[[17,136,4658],[114,664,11969430]]
out['rectangle']={'x_max':a['X'],'y_max':a['Y'],'hits':a['hits']}
(d/'audit.json').write_text(json.dumps(out,indent=2)+'\n')
