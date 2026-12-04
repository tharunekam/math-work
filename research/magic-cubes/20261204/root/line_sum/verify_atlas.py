"""Independent arbitrary-precision checks of the eight-cell catalog and numerical source."""
import hashlib,json,sys
from pathlib import Path
from fractions import Fraction as F
from math import gcd
from collections import Counter,defaultdict
from sympy import factorint
from sympy.external.gmpy import iroot
h=Path(__file__).resolve().parent
catalog=Path(sys.argv[1]);groups=defaultdict(list)
for l in catalog.read_text().splitlines():
 d,x,y,s=map(int,l.split());assert gcd(x,y)==1 and x<y<=4000 and x**3+y**3==d*s**3
 groups[d].append((x,y))
assert all(len(z)==len(set(z))>=2 and max(factorint(d).values(),default=0)<=2 for d,z in groups.items())
assert len({z for v in groups.values() for z in v})==sum(map(len,groups.values()))
# Independent direct projective-class grouping for the entire small H=75 universe.
small=defaultdict(list)
for y in range(2,76):
 for x in range(1,y):
  if gcd(x,y)==1:
   d=1
   for p,e in factorint(x**3+y**3).items():d*=int(p)**(e%3)
   small[d].append((x,y))
assert all(set(small[d])=={t for t in groups[d] if t[1]<=75} for d in small if len(small[d])>=2)
a=[];keys=set();boyer=None
for line in (h/'sum_atlas60000.log').read_text().splitlines():
 if not line.startswith('eight '):continue
 g=[None if x=='?' else int(x) for x in line.split()[1:]];pos=g.index(None)
 vals=[v**3 if v is not None else None for v in g];T=sum(vals[:3]);val=T-sum(v or 0 for v in vals[pos//3*3:pos//3*3+3]);vals[pos]=val
 assert all(sum(vals[i*3:i*3+3])==sum(vals[i::3])==T for i in range(3))
 key=tuple(sorted(v for v in g if v));assert key not in keys and len(set(key))==8 and len(set(vals))==9 and min(vals)>0
 keys.add(key);r,isexact=iroot(val,3);assert not isexact;r=int(r)
 z=min([r,r+1],key=lambda n:abs(n**3-val));entry=dict(roots=g,missing_value=val,common_sum=T,nearest_root=z,miss=val-z**3)
 a.append(entry)
 if key==(51,72,115,162,165,178,618,619):
  boyer=entry;assert T==241801435 and val==235788435
assert len(a)==119 and boyer
j=dict(catalog_sha256=hashlib.sha256(catalog.read_bytes()).hexdigest(),verified_classes=len(groups),verified_pairs=sum(map(len,groups.values())),class_size_histogram=dict(Counter(map(len,groups.values()))),small_exhaustive_limit=75,verified_eight_root_sets=len(a),smallest_entry=max(0,0),smallest_by_max_root=min(a,key=lambda e:max(v or 0 for v in e['roots'])),closest_by_absolute_cube_error=min(a,key=lambda e:abs(e['miss'])),closest_by_relative_cube_error=min(a,key=lambda e:F(abs(e['miss']),e['missing_value'])),boyer=boyer)
del j['smallest_entry']
(h/'atlas_verification.json').write_text(json.dumps(j,indent=2)+'\n');print(j['smallest_by_max_root'],j['closest_by_absolute_cube_error'])
