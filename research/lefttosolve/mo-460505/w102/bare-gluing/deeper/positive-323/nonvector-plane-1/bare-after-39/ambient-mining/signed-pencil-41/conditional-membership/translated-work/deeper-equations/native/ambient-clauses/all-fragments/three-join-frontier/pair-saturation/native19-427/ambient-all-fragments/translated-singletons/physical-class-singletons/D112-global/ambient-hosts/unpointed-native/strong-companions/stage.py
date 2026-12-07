"""Retain stable mark IDs, normalize both sign filters, and repair archived seeds exactly."""
from pathlib import Path
from itertools import combinations
import json
import hashlib
import struct
import argparse

here=Path(__file__).resolve().parent
pilot=here.parent.parent/'restored-native-pilot'
def main():
 p=argparse.ArgumentParser()
 p.add_argument('pairfile',type=Path)
 a=p.parse_args()
 lines=(pilot/'unpointed-positive-instance.txt').read_text().splitlines()
 ax=list(map(int,lines[0].split()));idx={a:i for i,a in enumerate(ax)};anchor={ax[x] for x in map(int,lines[1].split()[1:])}
 n=int(lines[2]);m=[list(map(int,l.split())) for l in lines[3:3+n]]
 restamp=json.loads((pilot/'unpointed-restamp-908233.json').read_bytes())
 prior={(h,q) for g,h,q in restamp['dropped_group_rows']};assert len(prior)==22
 pins={x for f in ('D112-signed.txt','D112-compulsory-host.txt') for x,v in [tuple(map(int,l.split())) for l in (pilot/f).read_text().splitlines()] if v}
 E={tuple(z) for z in json.loads(a.pairfile.read_bytes())['normalized_directions']}
 assert len(E)==2987 and all(a<b for a,b in E)
 assert hashlib.sha256(b''.join(struct.pack('<HH',*row) for row in sorted(E))).hexdigest()=='84e53fc168d2735e7881004da657cd5deaf599157b874d7947ae659c76cabfe8'
 ids={(r[0],r[1]):i for i,r in enumerate(m)}
 shorts=[{ax[x] for b,x in enumerate(row[3:]) if row[1]>>b&1} for row in m]
 def conflicts(ss):
  return any(p in E for p in combinations(sorted(ss),2))
 assert not conflicts(anchor)
 invalid={i for i,r in enumerate(m) if tuple(r[:2]) in prior or shorts[i]&pins or conflicts(anchor|shorts[i])}
 fixed={9068}
 assert not fixed&invalid
 def repair(old):
  old=list(sorted(set(old)-invalid))
  def mask(sel):
   u=0
   for i in sel:u|=m[i][2]
   return u
  opts=[]
  for size in range(len(old)+1):
   for omit in combinations(set(old)-fixed,size):
    left=set(old)-set(omit);points=anchor.union(*(shorts[i] for i in left))
    if not conflicts(points):opts.append((mask(left).bit_count(),sorted(left)))
   if opts:break
  assert opts
  return max(opts)[1]
 old27=[ids[tuple(map(int,l.split()))] for l in (pilot/'unpointed-27-raw.txt').read_text().splitlines()[1:]]
 sources=[old27]
 for row in lines[3+n+1::2]:sources.append(list(map(int,row.split()))[1:])
 seeds=[repair(s) for s in sources]
 assert all(fixed<=set(x) for x in seeds)
 with (here/'constraints.txt').open('w') as out:
  print(len(pins),*(idx[p] for p in sorted(pins)),file=out)
  print(len(prior),*(ids[p] for p in sorted(prior)),file=out)
  print(len(E),file=out)
  for a,b in sorted(E):print(idx[a],idx[b],file=out)
  print(len(fixed),*fixed,file=out)
  print(len(seeds),file=out)
  for s in seeds:print(len(s),*s,file=out)
 def save(sel):
  G=0
  for j in sel:G|=m[j][2]
  return G.bit_count()
 summary={'input_markings':n,'signed_drops':len(prior),'new_intrinsic_rows':len(invalid)-len(prior),'surviving_individual_markings':n-len(invalid),
  'fixed_donor_mark_id':9068,'fixed_donor':m[9068][:3],'fixed_short_axes':sorted(anchor),'fixed_nonshort_axes':sorted(pins),
  'archived_27_repaired_groups':save(seeds[0]),'archived_27_repaired_host_quads':[m[i][:2] for i in seeds[0]],
  'old27_removed':sorted([m[i][:2] for i in set(old27)-set(seeds[0])]),'all_repaired_seed_groups':[save(s) for s in seeds]}
 (here/'stage-summary.json').write_text(json.dumps(summary,indent=2)+'\n')
 with (here/'baseline.txt').open('w') as out:
  print(0,0,save(seeds[0]),file=out)
  for i in seeds[0]:print(*m[i][:2],file=out)
 print(summary['surviving_individual_markings'],summary['all_repaired_seed_groups'],summary['old27_removed'])
if __name__=='__main__':main()
