from pathlib import Path
import datetime as dt,json,urllib.request,urllib.parse,hashlib,concurrent.futures
here=Path(__file__).resolve().parent
prior=json.loads((here/'physical-and-signed-385.json').read_text())
group=list(prior['physical'])
extra=json.loads((here/'../official-five-2219.json').read_text())['targets'][:2]
head='reductions/OeisA247824.conjecture_2.R2.H4.R1.H1.R1.H4.R1.lean'
paths=list(dict.fromkeys(group+[head]+extra))
now=lambda:dt.datetime.now(dt.timezone.utc).isoformat()
def obtain(row):
 name,opts=row
 key=name+str(opts)
 attempts=[]
 for domain in ['https://lefttosolve.com','https://www.lefttosolve.com']:
  url=domain+'/api/'+name+'?'+urllib.parse.urlencode({'view':'earliest','paths':','.join(paths),**opts})
  req=urllib.request.Request(url,headers={'User-Agent':'math-work-W844-publication-progress','Accept':'application/json'})
  start=now()
  try:
   with urllib.request.urlopen(req,timeout=15) as response:
    raw=response.read(); http=response.status
   payload=json.loads(raw)
   return key,{'start':start,'observed':now(),'url':url,'status':http,'sha256':hashlib.sha256(raw).hexdigest(),'raw':raw.decode(),'prior_attempts':attempts}
  except Exception as e:
   attempts.append({'start':start,'end':now(),'url':url,'error':str(e)})
 return key,{'attempts':attempts}
if __name__=='__main__':
 requests=[('queue',{}),('pending',{'by':'tharunekam'}),('pending',{'by':'julianibarz'})]
 dest=here/'live-matching-signed-0147.json'
 report={'start':now(),'paths':paths,'views':{}}
 with concurrent.futures.ThreadPoolExecutor(max_workers=3) as pool:
  for f in concurrent.futures.as_completed([pool.submit(obtain,r) for r in requests]):
   key,response=f.result()
   report['views'][key]=response
   report['observed']=now()
   temp=dest.with_suffix('.pending');temp.write_text(json.dumps(report,indent=2)+'\n');temp.replace(dest)
   if 'raw' in response:
    v=json.loads(response['raw'])
    print(key,response['status'],v.get('asOf'),[(k,x.get('seq')) for k,x in v.get('earliest',{}).items()],flush=True)
   else: print(key,response['attempts'],flush=True)
