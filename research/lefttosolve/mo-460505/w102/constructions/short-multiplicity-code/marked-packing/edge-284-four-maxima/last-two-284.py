import runpy,json
from pathlib import Path
M=runpy.run_path('low-pairs-284.py')
pts=[i for i in range(1,729) if i==M['rep'](i)]
def dot(x,y):
 s=0
 while x and y:s+=x%3*(y%3);x//=3;y//=3
 return s%3
src=json.load(open('symmetry-284.json'));worlds=[e['core']+p[:2] for e in src for p in e['pairs']]
out=[]
for n in [312,458]:
 v=worlds[n]; w=[4]*4+[1]*9+[3]*3+[2,3,3];records=[]
 for f in pts:
  inside=[dot(f,x)==0 for x in v];W=sum(z*a for z,a in zip(inside,w));A=sum(all(inside[i] for i in b) for b in M['coreblocks'])
  l1=sum(inside[a] and inside[b] for a,b in M['singles']);l2=sum(inside[a] and inside[b] for a,b in M['required'])
  rem=W-2-3*A-l1-l2
  if rem<0:records.append(dict(f=f,W=W,A=A,l1=l1,l2=l2,remaining=rem))
 print(n,'negative',len(records),str(records[:3]));out.append(dict(id=n,points=v,violations=records))
Path('last-two-284.json').write_text(json.dumps(out)+'\n')
