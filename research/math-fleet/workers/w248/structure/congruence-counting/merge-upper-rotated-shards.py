import json,sys
from pathlib import Path
radius,bits=map(int,sys.argv[1:]);fold=Path(f'rotated{radius}');data=None
cases={};frames={};layers=[0]*(radius+1)
for i in range(1<<bits):
 z=json.loads((fold/f'part-{i:02}.json').read_text())
 if data is None:
  data={k:v for k,v in z.items() if k not in ('height','projectiveBall','modulusTests','physicalHits','layers','byLevel','framePruned','frames')}
  for k in ('height','projectiveBall','modulusTests','physicalHits','framePruned'):data[k]=0
 data['height']=max(data['height'],z['height'])
 for k in ('projectiveBall','modulusTests','physicalHits','framePruned'):data[k]+=z[k]
 layers=[a+b for a,b in zip(layers,z['layers'],strict=True)]
 for n,rs in z['byLevel']:
  bucket=cases.setdefault(n,{})
  for a,b,s,d in rs:
   key=(a,b,s);bucket[key]=min(bucket.get(key,d),d)
 for w in z['frames']:
  n=w[0]
  if n in frames:assert frames[n]==w
  frames[n]=w
a,b=0,1
for i in range(radius+4):a,b=b,a+b
assert sum(layers)==data['projectiveBall']==2*a-6
out={'radius':radius,'minimumLevel':data['minimumLevel'],'minimumSplit':data['minimumSplit'],'height':data['height'],'projectiveBall':data['projectiveBall'],'modulusTests':data['modulusTests'],'physicalHits':data['physicalHits'],'layers':layers,'byLevel':[[n,[[*k,d]for k,d in sorted(rs.items())]]for n,rs in sorted(cases.items())],'framePruned':data['framePruned'],'frames':[frames[n]for n in sorted(frames)]}
Path(f'upper-rotated-{radius}.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
print(radius,data['projectiveBall'],len(cases),sum(map(len,cases.values())),len(frames))
