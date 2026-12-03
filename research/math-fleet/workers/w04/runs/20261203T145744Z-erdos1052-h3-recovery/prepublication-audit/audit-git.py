from pathlib import Path
import datetime,json,os,subprocess,tempfile,concurrent.futures,urllib.parse,urllib.request
p=Path(__file__).resolve().parent;root=p.parents[1];pri=root/'w04-recovery-audit';support=root/'w04-browser-reconcile'
read=lambda x:json.loads(x.read_bytes())
c=read(p.parent/'candidate.json');orig=read(pri/'Erdos1052-108944-ready-audit.json');inv=read(p/'pr-inventory.json')['searches'];extra=read(p/'connector-named-open.json')['rows'];anc=orig['exact_and_ancestors']['ancestors'];target=anc[0];rt=anc[-1];pathnames=['proofs/'+name+'.lean' for name in anc]
rows={z['pr'] for s in inv.values() for z in s['rows']}.union(z['pr'] for z in extra)
remote='https://github.com/lefttosolve2/open-math-agents.git'; controlurl='https://github.com/tharunekam/math-work.git'
def ts():return datetime.datetime.now(datetime.timezone.utc).isoformat()
def git(repo,*args,data=None,check=True,timeout=95):
 return subprocess.run(['git','-c','gc.auto=0','-c','maintenance.auto=false','-C',str(repo),*args],input=data,check=check,capture_output=True,text=True,timeout=timeout)
gitdir=Path(tempfile.mkdtemp(prefix='w04-h3-prepub-'))/'audit.git';gitdir.mkdir();git(gitdir,'init','--bare','-q')
alts=[p.parent/'checkout/.git/objects',support/'canonical.git/objects',support/'h2-canonical-latest.git/objects',Path('/tmp/w04-bounded-survey/a242-allbatch/batch-refs.git/objects'),Path('/tmp/w04-bounded-survey/current.git/objects'),support/'coordination.git/objects']
(gitdir/'objects/info/alternates').write_text('\n'.join(str(x.resolve()) for x in alts if x.exists())+'\n')
(p/'temporary-bare-path.txt').write_text(str(gitdir)+'\n')
def read_ad():
 result=git(gitdir,'ls-remote',remote,'refs/heads/main',*[f'refs/pull/{n}/head' for n in sorted(rows)])
 d={k:s for s,k in (x.split() for x in result.stdout.splitlines())};head=d.pop('refs/heads/main');return head,{int(x.split('/')[2]):s for x,s in d.items()}
def control():
 h=git(gitdir,'ls-remote',controlurl,'refs/heads/math-fleet-control').stdout.split()[0]
 git(gitdir,'fetch','--no-tags','--no-write-fetch-head','--depth=1','--filter=blob:none',controlurl,h)
 j=json.loads(git(gitdir,'show',h+':research/math-fleet/CONTROL.json').stdout); wr=j['workers']['w04'];lease=wr.get('lease') or {}; exact=j['targets'].get(target,{})
 sanitized={'updated_at':j['updated_at'],'head':h,'revision':j['revision'],'w04':{k:wr[k] for k in ('worker_id','generation') if k in wr},'lease':{k:v for k,v in lease.items() if k in ('generation','worker_generation','target_generation','owner','run_id','target','purpose','expires_at','acquired_at')},'target_record':{k:v for k,v in exact.items() if k in ('worker','worker_id','generation','target_generation','run_id','owner','status','expires_at','state','hold','publish_intent')},'exact_or_ancestor_or_descendant_claims':[],'other_related_worker_leases':[]}
 for k,v in j['targets'].items():
  if k==target or k in anc or k.startswith(target+'.'):
   sanitized['exact_or_ancestor_or_descendant_claims'].append({'id':k,'keys':{a:v[a] for a in ('worker','generation','lease','status','state','stage','worker_id','worker_generation','target_generation','run_id','owner') if a in v and a!='lease'}})
 for w,z in j['workers'].items():
  t=(z.get('lease') or {}).get('target')
  if w!='w04' and t and (t in anc or t.startswith(target+'.')):sanitized['other_related_worker_leases'].append([w,t])
 sanitized['worker_keys']=list(wr);sanitized['lease_keys']=list(lease);sanitized['target_keys']=list(exact)
 return sanitized
with concurrent.futures.ThreadPoolExecutor(max_workers=2) as ex:
 ad=ex.submit(read_ad);coord=ex.submit(control);head,heads=ad.result();colo=coord.result()
(p/'control-snapshot.json').write_text(json.dumps(colo,indent=2)+'\n')
(p/'advertised-heads.json').write_text(json.dumps({'at':ts(),'canonical':head,'heads':heads,'unadvertised':sorted(rows-set(heads))},indent=2)+'\n')
print('canonical',head,'PRs',len(rows),'advertised',len(heads),'missing',sorted(rows-set(heads)),'CONTROL',colo['head'],flush=True)
