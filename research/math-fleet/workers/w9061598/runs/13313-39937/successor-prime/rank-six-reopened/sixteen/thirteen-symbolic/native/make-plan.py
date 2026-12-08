from pathlib import Path
import json
base=next(Path('e1052/worker').rglob('rank-six-shorter/paired/cases.txt')).parent
early=base.parents[1]/'rank-five-shorter/symbolic/early'
cases=[list(map(int,s.split())) for s in (base/'cases.txt').read_text().splitlines()]
plan=json.loads((early/'gmp-union-plan.json').read_text())
prev={}
for i,(j,m,h,lo,hi) in enumerate(cases):
 key=f'{j}/{m}/{h}'; rec=[]
 for s in [0,2,4,6]:
  meta=json.loads((base/f'native-47968789781/shard-{s}.json').read_text())
  assert meta['terminal']=='success'
  row=next(v for v in meta['records'] if v['case']==i)
  assert row['cofactorDivisors']==0
  rec.append([row['firstK'],row['lastK']])
 for s in plan['segments']:
  if s['mask'] & (1<<i):rec.append([s['lo'],s['hi']])
 if i in [0,1,4,5,8]:
  rec.append([lo,hi])
 prev[key]=rec
current=json.loads(Path('e1052/research/short-pair-union.json').read_text())
def subtract(lo,hi,obsolete):
 alive=[[lo,hi]]
 for a,b in sorted(obsolete):
  out=[]
  for l,h in alive:
   if h<a or b<l:out.append([l,h]);continue
   if l<a:out.append([l,a-1])
   if h>b:out.append([b+1,h])
  alive=out
 return alive
keep=[]
for t in current:
 j,m,h=map(int,t['key'].split('/'))
 old=list(prev.get(t['key'],[]))+plan['unconditionalCuts']
 if m==26626 and h==1:old.append([112770423362,555135766951])
 for l,r in subtract(t['a'],t['b'],old):keep.append([t['key'],l,r])
keys=sorted(set(v[0] for v in keep),key=lambda s:list(map(int,s.split('/'))))
bounds=sorted(set(w for _,a,b in keep for w in (a,b+1)))
segs=[]
for a,b in zip(bounds,bounds[1:]):
 mask=sum(1<<i for i,c in enumerate(keys) if any(k==c and l<=a and b-1<=h for k,l,h in keep))
 if not mask:continue
 if segs and segs[-1][1]+1==a and segs[-1][2]==mask:segs[-1][1]=b-1
 else:segs.append([a,b-1,mask])
out=Path('e1052/research/short-native');out.mkdir(exist_ok=True)
(out/'cases.txt').write_text(''.join(k.replace('/',' ')+' 0 0\n' for k in keys))
(out/'segments.txt').write_text(''.join(f'{a} {b} {m}\n' for a,b,m in segs))
(out/'manifest.json').write_text(json.dumps(dict(cases=keys,retained=keep,segments=[[a,b,str(m)] for a,b,m in segs],unique=sum(b-a+1 for a,b,_ in segs),caseParameters=sum(b-a+1 for _,a,b in keep)),separators=(',',':'))+'\n')
print(len(current),len(keys),len(segs),sum(b-a+1 for a,b,_ in segs),sum(b-a+1 for _,a,b in keep))
