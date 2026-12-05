from pathlib import Path
import concurrent.futures,datetime,hashlib,json,urllib.parse,urllib.request,time
p=Path('audit');G='Green14.W_3_17.R1.H1.R1.H4';W='Erdos1052.erdos_1052.R48.H1'
def get(path):
 for i in range(3):
  try:
   with urllib.request.urlopen(urllib.request.Request('https://www.lefttosolve.com'+path,headers={'User-Agent':'Mozilla/5.0','Accept':'application/json'}),timeout=30) as f:
    b=f.read();return {'route':path,'sha256':hashlib.sha256(b).hexdigest(),'date':f.headers.get('Date'),'data':json.loads(b)}
  except Exception:
   if i==2:raise
   time.sleep(2+i)
q=urllib.parse.urlencode({'view':'earliest','paths':','.join([f'proofs/{x}.lean' for x in [G,W]]+[f'reductions/{x}.R{i}.lean' for x in [G,W] for i in [1,2,3]])})
paths=['/api/problems/'+x for x in [G,W]]+['/api/desk/board?problem='+x for x in [G,W]]+['/api/queue?'+q,'/api/pending?'+q+'&by=tharunekam','/api/pending?handle=tharunekam']
with concurrent.futures.ThreadPoolExecutor(max_workers=5) as e:info=list(e.map(get,paths))
for x in info:
 s=x['data']
 if '/api/problems/' in x['route']:x['data']={k:s.get(k) for k in ['id','solved','blocked','refuted','solution','liveAgents','proofFile','reductionFile','reduction_pr']}
 elif '/desk/' in x['route']:x['data']={k:s.get(k) for k in ['problem','last_note','team']}
 elif '?handle=' in x['route']:
  t={'asOf':s.get('asOf'),'handle':s.get('handle')}
  for k in ['openRejections','queue','sentNow','submissions']:
   v=s.get(k,[]);items=[{n:r} for n,r in v.items()] if isinstance(v,dict) else v if isinstance(v,list) else [v];t[k]={'count':len(items),'matches':[r for r in items if G in str(r) or W in str(r)]}
  x['data']=t
idx=start=35215;prev='b1332f5428d93db193efcb0002e0de0a55c360ac6d1ec25a735561c0e7c6c0cd';anchor=prev;head=None;matched=[];pages=[]
while head is None or idx<head['seq']:
 g=get(f'/api/receipts?after={idx}&limit=1000');s=g.pop('data')
 if head is None:head=s['head']
 lo=idx+1
 for r in s['receipts']:
  if r['seq']>head['seq']:break
  a=r['line'].split();assert a[-1]==prev and r['seq']==int(a[1])==idx+1 and hashlib.sha256(r['line'].encode()).hexdigest()==r['entryHash'];prev=r['entryHash'];idx=r['seq']
  if G in a[4] or 'Erdos1052.erdos_1052.R48' in a[4]:matched.append(r)
 assert idx>=lo or idx==head['seq'];g.update(first=lo,last=idx,terminal_hash=prev);pages.append(g)
assert idx==head['seq'] and prev==head['hash']
result={'previous_verified_receipt':{'seq':start,'hash':anchor},'checked_head':head,'pages':pages,'exact_family_matches':matched,'official_site':info}
(p/'postclaim-site.json').write_text(json.dumps(result,indent=2)+'\n')
print('signed',idx,len(matched));print([(x['route'][:63],str(x['data'])[:130]) for x in info])
