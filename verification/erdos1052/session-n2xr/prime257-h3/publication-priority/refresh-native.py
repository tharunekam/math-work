#!/usr/bin/env python3
"""Read-only exact-path public priority refresh. Writes evidence in this directory.
This does not inspect all open batch PRs, authorize publication, or alter GitHub.
"""
import concurrent.futures, datetime, hashlib, json, urllib.error, urllib.parse, urllib.request
from pathlib import Path
HERE=Path(__file__).resolve().parent
AUDIT=json.loads((HERE/'direct-pr-audit.json').read_text())
TARGET=AUDIT['target_path']
SESSION='sess-20261211-2304-n2xr'
BASE='https://lefttosolve.com'
QUERIES=[('signed','/api/queue',{'view':'earliest','paths':TARGET}),('pending-excluding-tharunekam','/api/pending',{'view':'earliest','paths':TARGET,'by':'tharunekam'}),('pending-excluding-lefttosolve2','/api/pending',{'view':'earliest','paths':TARGET,'by':'lefttosolve2'})]
def utc(): return datetime.datetime.now(datetime.timezone.utc)
def fetch(item):
 name,route,query=item
 url=BASE+route+'?'+urllib.parse.urlencode(query)
 started=utc()
 req=urllib.request.Request(url,headers={'User-Agent':SESSION+'-priority-audit','Accept':'application/json','Cache-Control':'no-cache'})
 row={'name':name,'url':url,'started_utc':started.isoformat()}
 try:
  with urllib.request.urlopen(req,timeout=30) as response:
   body=response.read();row.update(http=response.status,headers=dict(response.headers),body=body.decode(),sha256=hashlib.sha256(body).hexdigest())
 except urllib.error.HTTPError as exc:
  body=exc.read();row.update(http=exc.code,headers=dict(exc.headers),body=body.decode(errors='replace'),sha256=hashlib.sha256(body).hexdigest())
 except Exception as exc:
  row['error']=str(exc)
 row['completed_utc']=utc().isoformat()
 try: data=json.loads(row.get('body',''))
 except (ValueError,TypeError): data={}
 valid=row.get('http')==200 and isinstance(data,dict) and isinstance(data.get('earliest'),dict)
 if name=='signed': valid=valid and data.get('enabled') is True and data.get('live') is True
 occupied=[]
 for key,value in data.get('earliest',{}).items() if isinstance(data.get('earliest'),dict) else []:
  if key==TARGET or key.lower()==Path(TARGET).stem.lower():
   occupied.append({'key':key,'entry':value})
  else: valid=False
 if name!='signed' and data.get('asOf'):
  try:
   stamp=datetime.datetime.fromisoformat(data['asOf'].replace('Z','+00:00'))
   row['snapshot_as_of']=data['asOf'];row['snapshot_age_seconds_at_completion']=(utc()-stamp).total_seconds()
  except ValueError: row['snapshot_time_parse_error']=True
 row.update(valid_exact_path_response=valid,occupied=occupied)
 return row
with concurrent.futures.ThreadPoolExecutor(max_workers=3) as pool:
 rows=list(pool.map(fetch,QUERIES))
now=utc()
report={'session_id':SESSION,'target_path':TARGET,'observed_utc':now.isoformat(),'kind':'READ_ONLY_NATIVE_PRIORITY_REFRESH','rows':rows,'any_exact_filing_observed':any(r['occupied'] for r in rows),'all_responses_valid':all(r['valid_exact_path_response'] for r in rows),'limitations':['The pending service reports a cached asOf snapshot; record its age instead of treating HTTP freshness as snapshot freshness.','The earliest-path service does not cover every all-author open batch PR; independently refresh directly inspected batch file lists before publication.','This observation is not a lock or a publication approval. Keep the current stock-check acceptance and ownership requirements.'],'preserved_h4_receipt':68946,'w406_original_blob':'7763750253da0cb704521403e71e114c8b74fc1e'}
out=HERE/('native-refresh-'+now.strftime('%Y%m%dT%H%M%SZ')+'.json')
out.write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({'output':str(out),'any_exact_filing_observed':report['any_exact_filing_observed'],'all_responses_valid':report['all_responses_valid'],'snapshots':[{'name':r['name'],'http':r.get('http'),'as_of':r.get('snapshot_as_of'),'age_seconds':r.get('snapshot_age_seconds_at_completion'),'occupied':r['occupied']} for r in rows]},indent=2))
raise SystemExit(0 if report['all_responses_valid'] and not report['any_exact_filing_observed'] else 2)
