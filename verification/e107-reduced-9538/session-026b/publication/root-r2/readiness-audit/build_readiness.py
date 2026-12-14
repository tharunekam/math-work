from pathlib import Path
import hashlib,json,re,subprocess,os,datetime
ROOT=Path('/workspace/scratch/448e01ac7b0a')
D=ROOT/'e107-026b/publication/readiness-audit'
checks=[]
def need(ok,label):
 checks.append({'label':label,'passed':bool(ok)})
 if not ok: raise ValueError(label)
def ident(p):
 b=p.read_bytes(); return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def pinned(p,expected):
 v=ident(p)
 for k,x in expected.items(): need(v[k]==x,str(p.relative_to(ROOT))+': '+k)
 return v
parent='OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R2'
module='OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R2'
basepath='reductions/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H2.R2'
mapfile=D/'941d-publication-path-audit.json'
mapid=pinned(mapfile,{'bytes':31860,'sha256':'5991aa5868d81848d55195859889420633cd1fb1c883c56c5aeabff2f28a3a78'})
m=json.loads(mapfile.read_text())
reqfile=ROOT/'e107-026b/contract-review/root-group-request.json'
reqid=pinned(reqfile,{'bytes':240261,'sha256':'043e701d92ac6a581a490a109c9cd52ee80713ac6fa9e46dbdecf2acf7745b7b'})
groups=json.loads(reqfile.read_text())['groups']
parentfile=ROOT/'e107-026b/contract-review/OriginalRoot.lean'
parentid=pinned(parentfile,{'bytes':322143,'sha256':'e1ad997a5e1c281e0af7dec198350da35de60b5804e46e5f74320f94f5e0a1f2','git_blob':'6fb29295a576e9150d58b399930e0c6f0d6d208c'})
parenttypes=[l for l in parentfile.read_text().splitlines() if re.match(r'def H[1-4] : Prop :=',l)]
need(len(parenttypes)==4,'four exact Root parent propositions')
rows=json.loads((D/'q1-q2-immutable-source-bindings.json').read_text())+json.loads((D/'q3-q4-source-signatures.json').read_text())
intervals={1:[[0,163],[163,256]],2:[[256,366],[366,376],[376,434],[434,512]],3:[[512,657],[657,716],[716,768]],4:[[768,883],[883,990]]}
for r in rows:
 q=r['quadrant']; p=(ROOT/'e107-026b/contract-review'/('Q'+str(q)+'OriginalQuadrant.lean')) if q<3 else D/('Q'+str(q)+'OriginalQuadrant.lean')
 pinned(p,{k:r[k] for k in ('bytes','sha256','git_blob')})
 text=p.read_text(); lines=text.splitlines()
 imports=[l.removeprefix('import ') for l in lines if l.startswith('import ')]
 need(imports==[module],'Q'+str(q)+' exact sole canonical parent import')
 need(r['bytes']<=524288,'Q'+str(q)+' default file cap')
 namespace=parent+'_H'+str(q)+'_R2'
 need('namespace '+namespace in lines,'Q'+str(q)+' exact canonical namespace')
 defs=[l for l in lines if re.match(r'def H[1-4] : Prop :=',l)]
 expected=['def H'+str(k+1)+' : Prop := ∀ i : Nat, '+str(a)+' ≤ i → i < '+str(b)+' → RawRefuted i' for k,(a,b) in enumerate(intervals[q])]
 need(defs==expected,'Q'+str(q)+' exact literal subgroup hypotheses')
 main='theorem main : '+' → '.join('H'+str(k+1) for k in range(len(defs)))+' → '+parent+'.H'+str(q)+' := by'
 need([l for l in lines if l.startswith('theorem main :')]==[main],'Q'+str(q)+' exact main signature')
 argv=['git','--no-replace-objects','-C',str(ROOT/'math-work'),'ls-tree','-z',r['source_commit'],'--',r['source_path']]
 proc=subprocess.run(argv,env={**os.environ,'GIT_NO_LAZY_FETCH':'1'},stdout=subprocess.PIPE,stderr=subprocess.PIPE)
 (D/('Q'+str(q)+'.tree-final.stdout')).write_bytes(proc.stdout)
 (D/('Q'+str(q)+'.tree-final.stderr')).write_bytes(proc.stderr)
 need(proc.returncode==0,'Q'+str(q)+' immutable source tree exit zero')
 need(proc.stdout==('100644 blob '+r['git_blob']+'\t'+r['source_path']+'\0').encode(),'Q'+str(q)+' exact source commit path/blob tree membership')
 accepted=[]
 for g in groups:
  for e in g['exports']:
   if e['module']==module+'_H'+str(q)+'_R2':
    need(all(e['source'][k]==r[k] for k in ('bytes','sha256','git_blob')),'Q'+str(q)+' original group '+str(g['group'])+' export bytes identical')
    accepted.append({'group':g['group'],'status':g['status'],'acceptance_report':g['acceptance_report'],'source':e['source']})
 need({x['group'] for x in accepted}=={x[0] for x in intervals[q]},'Q'+str(q)+' all original required group exports present')
 r.update({'local_source':str(p),'imports':imports,'destination':basepath+'.H'+str(q)+'.R2.lean','hypothesis_intervals':intervals[q],'literal_subgroup_propositions':defs,'literal_main_signature':main,'literal_parent_proposition':parenttypes[q-1],'accepted_original_group_source_bindings':accepted,'native_tree_check':{'argv':argv,'exit_code':proc.returncode,'stdout':str(D/('Q'+str(q)+'.tree-final.stdout'))},'under_default_file_cap':True,'eligible_now':False,'next_required_gate':'After exact Root R2 is canonical and scope is freshly claimed, run the unchanged official stock checker on a fresh clean fork with these exact bytes.'})
rows.sort(key=lambda r:r['bytes'])
need([r['quadrant'] for r in rows]==[4,1,3,2],'ascending exact candidate byte ranking')
report={'schema':'e107-next-child-readiness-readonly-v1','session_id':'sess-20261214-0607-026b','observed_at_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'status':'SOURCE_BOUND_CHILD_READINESS_AUDIT_COMPLETE_PARENT_MERGE_PENDING','scope':'Source/path and dependency readiness only; no new proof or official stock execution.','checks_passed':len(checks),'blocking_findings':[],'checks':checks,'reviewer_source':ident(Path(__file__)),'inputs':{'publication_map':{'commit':'88336554df5d06d3e88e68395b7040b80d74a13e','path':'verification/e107-reduced-9538/session-941d/q3-q4-closeout/review/publication-path-audit.json',**mapid},'original_root_group_request':{'path':str(reqfile),**reqid}},'blocking_parent':{'path':basepath+'.lean','source':parentid,'fork_commit':'aa3bd4f4085cc9a9f50e91672a4357655a1dd5d2','pull_request':'https://github.com/lefttosolve2/open-math-agents/pull/293487','observed_state':'SUBMITTED reported by publishing owner; merged canonical availability not yet observed by this readiness audit.','publication_owner':'e107_root_r2_publication_026b; parent currently records submission/release. No competing publication action.'},'ranked_candidates':rows,'suggested_next_up_to_three_quadrants':[4,1,3],'file_constraints':m['constraints'],'source_cohort_boundary':m['source_cohort'],'tiny_closure_wrappers':{'standalone_eligible':False,'reason':'The already-proved 811B/1244B/1230B/966B Q1/Q2/Q3/Q4 closure wrappers import research graph modules. The official checker stages canonical parents and Mathlib, so these cannot simply be copied as standalone upstream proofs. Cohort objects are not silently interchangeable.'},'later_941d_waves':{'wave1':'Q3 and Q4 reductions require canonical Root R2.','wave2':'Five subgroup reductions require their corresponding canonical quadrant reduction.','wave3':'17 existing canonical leaf files require both parent levels; maximum leaf493035B is below524288B.','map_records':{'reductions':m['reductions'],'leaves_count':len(m['leaves'])},'attribution':'941d publication mapping and source-clean closeout, original source/proof authors preserved; no new claim of their native work.'},'before_any_filing':['Re-read latest shared ledger and take only an unclaimed scope using atomic protocol.','Observe exact canonical Root R2 source and target absence on current main.','Recheck all-state exact upstream filings to avoid duplicates.','Retain exact source cohort and run current clean-fork official stock checker; preserve full genuine receipt and warning.'],'limitations':['This receipt checks source identities and signatures, not a new elaboration or kernel replay.','Previously accepted original-group export bindings are source evidence from the already-authenticated root request; its original artifacts were not downloaded or rerun here.','941d SOURCE_CLEAN compatibility descendants remain a separate cohort and are not a new current-canonical stock acceptance.','Root PR submission is not merge verification.','No proof source, shared ledger, repository ref, claim, upstream file, workflow or PR was changed by this audit.']}
out=D/'next-child-readiness.json';out.write_text(json.dumps(report,indent=2,ensure_ascii=False)+'\n')
print(json.dumps({'path':str(out),**ident(out),'checks_passed':len(checks),'ranking':[r['quadrant'] for r in rows]},indent=2))
