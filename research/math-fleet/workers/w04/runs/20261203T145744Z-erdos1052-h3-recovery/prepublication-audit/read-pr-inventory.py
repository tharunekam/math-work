import concurrent.futures,datetime,json,pathlib,urllib.parse,urllib.request
p=pathlib.Path(__file__).resolve().parent
target='Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R3.H3.R1.H2.R1.H3'
base='2026-12-03T15:00:16Z';end=datetime.datetime.now(datetime.timezone.utc).replace(microsecond=0).isoformat().replace('+00:00','Z')
prefix='repo:lefttosolve2/open-math-agents is:pr is:open '
qs={'all_updated':prefix+'updated:'+base+'..'+end,'batch_updated':prefix+'in:title batch updated:'+base+'..'+end,'named_open':prefix+'"'+target+'" in:title,body'}
def query(kv):
 k,q=kv;data=[];tot=None;incomplete=False;page=1
 try:
  while True:
   url='https://api.github.com/search/issues?'+urllib.parse.urlencode({'q':q,'per_page':'100','page':str(page),'advanced_search':'true'})
   req=urllib.request.Request(url,headers={'User-Agent':'math-fleet-read-only'})
   with urllib.request.urlopen(req,timeout=22) as res:j=json.load(res)
   tot=j['total_count'];incomplete |= bool(j['incomplete_results'])
   if tot>1000:raise ValueError('search cap exceeded')
   data.extend({'pr':z['number'],'title':z['title'],'updated':z['updated_at']} for z in j['items'])
   if len(data)>=tot:break
   if not j['items']:raise ValueError('early terminal page')
   page+=1
  assert len({d['pr'] for d in data})==tot
  return k,{'source':'GitHub REST Search/issues','query':q,'total_count':tot,'seen_count':len(data),'incomplete_results':incomplete,'rows':data}
 except Exception as ex:return k,{'query':q,'error':str(ex)}
with concurrent.futures.ThreadPoolExecutor(max_workers=3) as exe:result=dict(exe.map(query,qs.items()))
out={'since':base,'through':end,'searches':result};(p/'pr-inventory.json').write_text(json.dumps(out,indent=2)+'\n')
print([(k,x.get('total_count'),x.get('incomplete_results'),x.get('error')) for k,x in result.items()],end)
