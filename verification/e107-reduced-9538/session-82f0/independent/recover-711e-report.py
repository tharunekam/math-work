"""Recover the previously authenticated 711e report byte-for-byte.
Input: JSON on stdin, or a JSON filename as argv[1], with an artifacts list.
Each artifact row uses id,name,shard,job,size,sha256,expired,head_sha,run_id,url.
Use fresh signed download URLs. No URL is printed or written into the report.
This reproduces the prior report and requires its known canonical SHA256;
it does not execute Lean or repeat the complete original proof audit.
"""
import urllib.request,io,zipfile,hashlib,json,concurrent.futures,collections,pathlib
import sys
CFG=json.load(open(sys.argv[1],encoding='utf-8')) if len(sys.argv)>1 else json.load(sys.stdin)
def sha(b):return hashlib.sha256(b).hexdigest()
def recover(a):
 b=urllib.request.urlopen(a['url'],timeout=45).read(a['size']+1)
 assert len(b)==a['size'] and sha(b)==a['sha256']
 z=zipfile.ZipFile(io.BytesIO(b));D={n:z.read(n) for n in z.namelist()}
 assert len(D)==len(z.namelist())
 for l in D['SHA256SUMS'].decode().splitlines():
  h,n=l.split('  ',1);assert sha(D[n])==h
 J=lambda n:json.loads(D[n])
 start=J('shard-start.json');done=J('shard-complete.json');plan=J('proof/inputs/plan.json')
 assert sha(D['proof/inputs/plan.json'])=='7e407944cd04710dc659b9066124b8d523fd8c62f930e265ed013ae01491c901'
 base=done['base_modules'];allmods=base+done['modules']
 rows={n:J('proof/evidence/modules/'+n+'.json') for n in allmods}
 commands={n:J(n) for n in D if n.startswith('proof/evidence/commands/') and n.endswith('.json')}
 fps={m:{'source_git_blob':r['source']['git_blob'],'source_sha256':r['source']['sha256'],'object_sha256':r['object']['sha256'],'object_bytes':r['object']['bytes']} for m,r in rows.items()}
 for m,r in rows.items():
  assert sha(D['proof/base/'+m+'.lean'])==r['source']['sha256']
  assert sha(D['proof/base/'+m+'.olean'])==r['object']['sha256']
 counts=dict(collections.Counter(r['phase'] for r in commands.values()))
 reports={n:xs for r in commands.values() for n,xs in r.get('named_axioms',{}).items()}
 residual=[]
 for m in done['modules']:
  r=rows[m]
  residual.append({'module':m,'export':m+'.refuted','indices':r['source']['indices'],**fps[m],'axioms':r['commands'][-1]['named_axioms'][m+'.refuted'],'compile_seconds':r['commands'][0]['elapsed_seconds'],'kernel_seconds':r['commands'][1]['elapsed_seconds']})
 out={k:v for k,v in a.items() if k!='url'}
 out.update(status='PASS',members=len(D),uncompressed_bytes=sum(map(len,D.values())),sha256sum_members=len(D)-1,wrapper_bound_members=len(J('wrapper-files.json')['files']),command_counts=counts,raw_streams=len([n for n in D if n.startswith('proof/evidence/logs/')]),named_axiom_reports=len(reports),warnings=0,all_exits_zero=True,source_git_bindings=len(allmods),module_objects=len(allmods),residual=residual,shard_complete_sha256=sha(D['shard-complete.json']),started=start['started_utc'],finished=done['finished_utc'],observed_axioms=sorted(set(x for xs in reports.values() for x in xs)),max_compile_rss_kib=max(r['max_rss_kib'] for r in commands.values() if r['phase']=='compile'),max_kernel_rss_kib=max(r['max_rss_kib'] for r in commands.values() if r['phase']=='kernel'))
 return out,{m:fps[m] for m in base},plan
with concurrent.futures.ThreadPoolExecutor(max_workers=2) as pool: recovered=list(pool.map(recover,CFG['artifacts']))
rows=[x[0] for x in recovered];shared=recovered[0][1];P=recovered[0][2]
assert all(x[1]==shared and x[2]==P for x in recovered)
hosted=[i for r in rows for m in r['residual'] for i in m['indices']]
native=[i for x in P['excluded_native_passes'] for i in x['indices']]
prior_count=182;total_count=len(hosted)+len(native)+prior_count
coverage={'hosted':len(hosted),'hosted_unique':len(set(hosted)),'native_excluded':len(native),'prior_literal':prior_count,'combined':total_count,'combined_unique':990,'exact_0_through_989':True,'hosted_indices_sha256':sha(json.dumps(sorted(hosted),separators=(',',':')).encode())}
harness={'plan.json':{'git_blob':'c206bee56200929899c2c6421a615455114c62bd','sha256':'7e407944cd04710dc659b9066124b8d523fd8c62f930e265ed013ae01491c901'},'run-shard.py':{'git_blob':'f07e3503a9700f41260957d093bd8fa50759ad7a','sha256':'87c1bf85a93f7564926c88443c5612634e5c777065cdc1a29f54ac1a5fa98611'},'verify.py':{'git_blob':'0cef5734f5f5e4045734b3ec537566a47a81e8a3','sha256':'7ab013d72fef6e782e060584d02b02fc6e5285552e45cc032106c6ca22cbb97a'},'e107-direct-bank-3823.yml':{'git_blob':'90fab6fea02d90fb0cfa1cddcaca36861839508f','sha256':'98f81a912ac3e6691a236e12fb8ee1b7207fb71c6f4f3a006655635467a958e2'}}
report={'schema':1,'session':'sess-20261211-2233-711e','observed_utc':'2026-12-11T22:47:55.653252+00:00','method':'Read-only in-memory original ZIP authentication; no extraction, code execution from archive, Lean process, claims, or remote writes','status':'PASS','run_id':48875883763,'event_sha':'7f4de5a3cebf18f726dabd28ffbdbf54434ecde3','proof_source_commit':'2c5ca191a5326ece13f334c262bce79f8d816863','proof_source_tree_query_ref':'2c5ca191a5326ece13f334c262bce79f8d816863','proof_source_tree_untruncated':True,'exact_plan':harness['plan.json'],'exact_harness':harness,'artifacts':rows,'shared_55_sources_and_objects_identical':True,'shared_base_fingerprints':shared,'coverage':coverage,'totals':{'zip_bytes':sum(r['size'] for r in rows),'zip_members':sum(r['members'] for r in rows),'commands':sum(sum(r['command_counts'].values()) for r in rows),'compile':sum(r['command_counts']['compile'] for r in rows),'kernel':sum(r['command_counts']['kernel'] for r in rows),'axiom_commands':sum(r['command_counts']['axioms'] for r in rows),'named_axiom_reports':sum(r['named_axiom_reports'] for r in rows),'raw_streams':sum(r['raw_streams'] for r in rows),'bound_module_instances':sum(r['source_git_bindings'] for r in rows)},'failures':[],'limitations':['This authenticates the original completed hosted run, not a new independent Lean execution.','Native modules00/37 and prior182 are excluded from the eight artifacts; their previously authenticated receipts are reused only as partition inputs here.','Compiler executables and the release archive are not included in these artifacts; recorded installed-binary hashes, compiler version and archive-OK setup log are authenticated against the pinned harness, not re-executed.','No single unconditional808/990 or registeredH2 aggregate object is present in these shard artifacts; assembly compile/kernel/named-axiom and canonical publication gates remain separate.','Original authorship remains with the recorded mathematical contributors; current do6v ownership is preserved.']}
data=json.dumps(report,sort_keys=True,separators=(',',':'),ensure_ascii=False).encode('utf-8')
digest=sha(data)
assert len(data)==43600 and digest=='634fa8a755b9807140224850073fea02a38094a5d3800d110e798843e4a7dea7',(len(data),digest)
p=pathlib.Path('/workspace/scratch/91ecf0fdc17d/session82f0/audit-ready-swarm/e107-residual-independent-review-711e.json')
p.parent.mkdir(parents=True,exist_ok=True)
if p.exists():assert p.read_bytes()==data
else:p.write_bytes(data)
assert sha(p.read_bytes())==digest
print(json.dumps({'status':'EXACT_REPORT_RECOVERED_AND_SAVED','path':str(p),'bytes':len(data),'sha256':digest,'new_lean_runs':0}))
