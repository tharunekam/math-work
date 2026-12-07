"""Infer actual lines from translated triples that cannot span the same plane."""
import base64,collections,itertools,json,zlib
from pathlib import Path
from importlib.machinery import SourceFileLoader
b=Path(__file__).resolve().parent
g=SourceFileLoader('g',str(b/'project-boundary.py')).load_module();N=g.N
f=(b/'physical-1352-saturated.u8').read_bytes();assert g.digest(f)=='155cedd988dac3abf156017a33bb0b325e9c3ec94fe4a48b4015e234eb3198e9'
known=dict(tuple(map(int,l.split())) for l in (b/'known.tsv').read_bytes().splitlines())
d=json.loads((b/'new-exterior-signed.json').read_bytes());mask=zlib.decompress(base64.b64decode(d['mask_zlib_base64'])); assert g.digest(mask)==d['after']
groups=collections.defaultdict(list);pos=[]
for plane in range(len(f)//N):
 pts=[x for x,v in enumerate(f[plane*N:(plane+1)*N]) if v==1];pos.append(pts)
 for tri in itertools.combinations(pts,3):
  x,y,z=tri;t=g.add(g.add(x,y),z);arms=tuple(sorted({g.rep[g.add(a,g.neg[c])] for a,c in itertools.combinations(tri,2)}))
  if any(known.get(d)==t for d in arms):continue
  for c in tri:
   a,bv=sorted(g.add(a,g.neg[c]) for a in tri if a!=c);groups[(a,bv)].append((plane,c,arms,t))
pr=[];seen=set();unique={};conflict=[];maxcap=0
for (u,v),things in groups.items():
 if len(things)<2:continue
 for (i,x,arms,t),(j,y,arms2,t2) in itertools.combinations(things,2):
  r=g.add(y,g.neg[x]);assert arms==arms2 and t==t2
  if i==j and not r:continue
  normalized=(i,j,r,arms,t) if i<j or (i==j and r<g.neg[r]) else (j,i,g.neg[r],arms,t)
  if normalized in seen:continue
  seen.add(normalized);separate=None
  if i==j==2 and r:separate=['aperiodic',i,r]
  if not separate:
   for q in pos[i]:
    k=g.add(q,r)
    if f[j*N+k]==2:separate=['opposite',i*N+q,j*N+k];break
  if not separate:
   for q in pos[j]:
    k=g.add(q,g.neg[r])
    if f[i*N+k]==2:separate=['opposite',j*N+q,i*N+k];break
  if not separate:continue
  key=arms[0]*N+t
  dct=dict(key=key,arms=arms,i=i,j=j,r=r,triple=[x,g.add(x,u),g.add(x,v)],direction=separate)
  pr.append(dct);unique.setdefault(key,dct)
  if any(g.masked(mask,a*N+t) or a in known and known[a]!=t for a in arms):conflict.append(dct)
out=dict(input_physical=g.digest(f),input_signed=g.digest(mask),alignments=len(seen),forced_occurrences=len(pr),forced_families=len(unique),contradictions=conflict,proofs=list(unique.values()))
(b/'forced-signed-intersections.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
print(len(seen),len(pr),len(unique),'contradictions',len(conflict),'first',list(unique)[:25])
