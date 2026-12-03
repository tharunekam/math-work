import json,pathlib,urllib.request,urllib.parse,datetime,hashlib
p=pathlib.Path(__file__).resolve().parent;domain='https://lefttosolve.com';u=domain+'/api/pending?handle=tharunekam&view=open-rejections';seen=set();pages=[];allrows=[]
while u:
 parsed=urllib.parse.urlparse(u); assert parsed.scheme=='https' and parsed.netloc=='lefttosolve.com' and parsed.path=='/api/pending' and u not in seen
 seen.add(u);req=urllib.request.Request(u,headers={'User-Agent':'math-fleet-read-only','Accept':'application/json'})
 with urllib.request.urlopen(req,timeout=20) as res:raw=res.read();j=json.loads(raw);at=res.headers.get('Date')
 rows=next((v for k,v in j.items() if isinstance(v,list)),[]);allrows+=rows
 nxt=j.get('next');pages.append({'url':u,'keys':list(j),'received_at':at,'asOf':j.get('asOf'),'sha256':hashlib.sha256(raw).hexdigest(),'count':len(rows),'next':nxt})
 if not nxt:break
 if isinstance(nxt,str):u=urllib.parse.urljoin(domain,nxt)
 else:raise ValueError('unknown pagination '+repr(nxt))
target=json.loads((p.parent/'candidate.json').read_bytes())['path'][7:-5];held=[target,'oeis-a242879.R1.H1','oeis-a172125','Green14.W_3_15.R1.H1.R1.H3.R1.H3.R1.H4']
out={'at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'pages':pages,'row_count':len(allrows),'rows':allrows,'related_matches':{t:[r for r in allrows if t.lower() in json.dumps(r).lower()] for t in held}}
(p/'open-rejections-tharunekam.json').write_text(json.dumps(out,indent=2,ensure_ascii=False)+'\n')
print(len(pages),len(allrows),[(k,len(v)) for k,v in out['related_matches'].items()],str(pages)[:370],flush=True)
