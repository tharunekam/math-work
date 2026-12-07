"""Enumerate the possible individual signed totals of all physical axes in the 15-way model."""
import json,zlib,base64,struct,hashlib,collections
from pathlib import Path
from importlib.machinery import SourceFileLoader
base=Path(__file__).resolve().parent
g=SourceFileLoader('geometry',str(base/'project-boundary.py')).load_module()
d=json.loads((base/'wings-qualified.json').read_bytes());mask=zlib.decompress(base64.b64decode(d['mask_zlib_base64']));assert g.digest(mask)==d['mask_sha256']
j=json.loads((base/'15-native-boundary.json').read_bytes());known=dict(tuple(map(int,s.split()))for s in (base.parent/'classes/bare.txt').read_bytes().splitlines());known.update(j['condition']['cells'])
domains={a:[] for a in g.dirs}; families=[]
for a in g.dirs:
 for t in range(g.N):
  axes=sorted({g.rep[a],g.rep[g.add(a,t)],g.rep[g.add(a,g.neg[t])]}) if t else [a]
  if axes[0]!=a or (t and (len(axes)!=3 or a==0)):continue
  if any(g.masked(mask,g.N*x+t) or (x in known and known[x]!=t) for x in axes):continue
  if t and (g.rep[t] in known and known[g.rep[t]]==0):continue
  families.append([g.N*a+t,axes])
  for x in axes:domains[x].append(t)
for a,t in known.items(): assert domains[a]==[t]
counts=collections.Counter(len(xs) for a,xs in domains.items() if a not in known)
p=sorted((len(xs),a,xs)for a,xs in domains.items() if a not in known)
res={'complete_direction_count':len(domains),'fixed_directions':len(known),'feasible_count':len(families),'counts':sorted(counts.items()),'smallest':p[:40],'frozen':d['mask_sha256']}
(base/'signed-axis-domain.json').write_text(json.dumps(res,separators=(',',':'))+'\n')
(base/'signed-families-search.json.z').write_bytes(zlib.compress(json.dumps(families,separators=(',',':')).encode(),5))
print(len(known),len(families),[(n,a)for n,a,x in p[:25]],p[0])
