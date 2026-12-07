import json,sys
from pathlib import Path
r=json.loads(Path(sys.argv[2]).read_text());S=1<<60;G=S//8;members={41,107,181,241,541,2161,2521,103681};a=[[0,0],[0,0]]
f=iter(Path(sys.argv[1]).read_text().splitlines());assert next(f).split()==['966',str(S)]
for i,line in enumerate(f):
 k,s,o,d,n=map(int,line.split());assert divmod(i,483)==(k,s)
 for _ in range(n):
  p,t,*xs=map(int,next(f).split());assert len(xs)==2*t
  if p in (41,107):continue
  j=int(p not in members);a[k][j]=max(a[k][j],max([G]+xs[::2]))
assert a==[[461168601842738791,286441341625286869],[461168601842738791,230584300921369396]]
tail=max(int(v) for q in r['tail'] for v in q['cap']);assert tail==304004859387565119
assert all(x+2*max(y,tail)<S for x,y in a)
print(a,tail,'all three-field lists omitting 41 and 107 have strictly subunit cost')
