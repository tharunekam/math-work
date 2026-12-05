import json,pathlib,subprocess,itertools
cases=json.loads(pathlib.Path('Depth16AnchorFixtures.json').read_text())['cases']; records=[]
for case in cases:
 rank=case['anchor_rank']
 if rank<=3:continue
 n,nu,de=case['n'],case['p'],case['q'];second=case['second'];assert second>=1
 out=[]
 for third in range(second+1,nu*27//de+1):
  for extra in ([[]] if rank<=4 else [[k] for k in range(third+1,nu*64//de+1)]):
   cmd=['./depth16_anchor_prefix',*map(str,[n,nu,de,rank,case['anchor'],second,0,third,*extra])];r=json.loads(subprocess.check_output(cmd,text=True));out.append(r)
 cnt=sum(x['solutions'] for x in out); first=next((x['first_witness'] for x in out if x['solutions']),None); assert cnt==case['solutions'] and first==case['first_witness'];records.append(dict(n=n,anchor=case['anchor'],anchor_rank=rank,subtrees=len(out),solutions=cnt,first=first))
print(json.dumps(records))
