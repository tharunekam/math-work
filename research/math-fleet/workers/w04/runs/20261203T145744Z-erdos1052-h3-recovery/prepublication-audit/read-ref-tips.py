import json,datetime,subprocess,pathlib,concurrent.futures
p=pathlib.Path(__file__).resolve().parent;repo=(p/'temporary-bare-path.txt').read_text().strip()
urls={'canonical':'https://github.com/lefttosolve2/open-math-agents.git','control':'https://github.com/tharunekam/math-work.git'}
def native(k):
 ref='refs/heads/'+('main' if k=='canonical' else 'math-fleet-control'); g=subprocess.check_output(['git','-C',repo,'ls-remote',urls[k],ref],text=True,timeout=40);return k,g.split()[0]
with concurrent.futures.ThreadPoolExecutor(max_workers=2) as e:d=dict(e.map(native,urls))
ts=datetime.datetime.now(datetime.timezone.utc).isoformat()
if d['control']!=json.loads((p/'control-snapshot.json').read_bytes())['head']:
 h=d['control'];subprocess.run(['git','-c','gc.auto=0','-C',repo,'fetch','--no-tags','--no-write-fetch-head','--depth=1','--filter=blob:none',urls['control'],h],capture_output=True,check=True,timeout=45)
 j=json.loads(subprocess.check_output(['git','-C',repo,'show',h+':research/math-fleet/CONTROL.json']));tt=json.loads((p/'canonical-inspection.json').read_bytes())['ancestor_proof_entries'];target=next(iter(tt));wr=j['workers']['w04'];tr=j['targets'][target];keep={'expires_at','heartbeat_at','started_at','purpose','worker','worker_id','worker_generation','target_generation','generation','run_id','stage','action','status','target'}
 overlap={k:v.get('generation') for k,v in j['targets'].items() if k in tt or k.startswith(target+'.')};other={k:v['lease']['target'] for k,v in j['workers'].items() if k!='w04' and v.get('lease') and (v['lease'].get('target') in tt or str(v['lease'].get('target')).startswith(target+'.'))}
 snap={'observed_at':ts,'head':h,'revision':j['revision'],'updated_at':j['updated_at'],'worker_generation':wr['generation'],'lease':{k:v for k,v in (wr.get('lease') or {}).items() if k in keep},'target_generation':tr['generation'],'target_fence':{k:v for k,v in (tr.get('lease') or {}).items() if k in keep},'record_stage':(tr.get('record') or {}).get('stage'),'intent_present':bool(tr.get('publish_intent')),'overlapping_registered_targets':overlap,'other_related_worker_leases':other}
 (p/'control-latest.json').write_text(json.dumps(snap,indent=2)+'\n')
d['observed_at']=ts;(p/'closing-tip-read.json').write_text(json.dumps(d,indent=2)+'\n');print(d,flush=True)
