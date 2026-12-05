"""Reconcile sample-323 third orbit from saved rows; fill only absent canonical checks."""
import argparse,ctypes,json,importlib.util,sys,tempfile,subprocess
from pathlib import Path
from collections import Counter
from hashlib import sha256
from itertools import product
P=argparse.ArgumentParser(description=__doc__)
for name in ('canonical','geometry','scope','new-slices','output-directory','checker'):P.add_argument('--'+name,type=Path,required=True)
args=P.parse_args();sys.path.insert(0,str(args.geometry.resolve()));sys.path.insert(0,str(args.scope.resolve()))
import extend as E
from verify_wide import source_table,replay
from advance import direct_table

def need(cond,msg):
 if not cond:raise ValueError(msg)
def read(path):return json.loads(path.read_bytes())
def out(path,obj):path.write_bytes(E.canonical(obj)+b'\n')
def physical(value,expected):need(replay(D,value)==expected,'Geometry failed to replay')
S=args.scope;D3=S/'case-1392';outdir=args.output_directory;outdir.mkdir(exist_ok=True,parents=True)
canon=args.canonical;spec=importlib.util.spec_from_file_location('w102_immutable_orbit',canon/'screen-one-bose-orbit.py')
d=importlib.util.module_from_spec(spec);spec.loader.exec_module(d)
model=d.make_base(323);old=read(D3/'third-orbit-through-1177.json');context=read(D3/'third-through-1177-geometry.json');fixed=old['parent_hosts'];key=E.ident(fixed)
need(key=='3faa163bb92e58c7d12bde071a6a0d5ebf00ac8941bb76550707fe795fe0a9e7','Wrong parent')
before={r[0]:r for r in old['prior_orbit_rows']};need(list(before)==list(range(1,1178)),'First 1177 incomplete')
after={};certificates={};source_sha={}
for f in sorted(set((D3/'third-slices').glob('*.json'))|set(args.new_slices.glob('*.json'))):
 r=read(f);need(r['parent_sha256']==key and r['third_orbit']==23,'Different source')
 source_sha[f.name]=sha256(f.read_bytes()).hexdigest();certificates.update(r['geometry_certificates'])
 for w in r['rows']:
  i=w['case']
  if i in after:need(after[i]==w,'Conflicting restored row')
  else:after[i]=w
need(set(after)==set(range(1178,2821)),'Suffix is incomplete')
bank=read(S/'template-bank/three-certificate-bank.json')['proof_bank'];D0=source_table(canon,323)
for h in fixed:D0=direct_table(D0,model['long_orbit_seeds'][h['orbit']],h)
need(sha256(args.checker.read_bytes()).hexdigest()=='9fbfb6803f5eccec9aedb331b36b5b53115e0ca432a5ed960a492ec2bf4a3862','Binary mismatch')
lib=ctypes.CDLL(str(args.checker));tableT=ctypes.c_short*2187
with tempfile.TemporaryDirectory(dir=outdir)as td:
 tmp=Path(td);base=tmp/'base.json';out(base,model);hf=tmp/'hosts.json';out(hf,fixed)
 g,opts=d.options_after(base,fixed);i=min(opts,key=lambda n:(len(opts[n]),n));choices=sorted(opts[i],key=lambda t:(t[3],t[4]))
 need(i==23 and len(choices)==705,'Unexpected compulsory orbit')
 d.options_after=lambda _b,_f:(g,{i:[]})
 r=json.loads(E.canonical(d.screen(323,hf,0,args.checker)))
 W=[];surv=[];pruned={};learned=[];base_stats=Counter();fills=0;reconstructed=0
 for j,(_,_,_,v,a)in enumerate(choices):
  for sa,sv in product((0,1),repeat=2):
   ix=4*j+2*sa+sv+1;h={'orbit':23,'vertex_v':list(g['PG'][v]),'vertex_a':list(g['PG'][a]),'signs':[sa,sv]}
   D=direct_table(D0,model['long_orbit_seeds'][23],h)
   proof=None;receipt=None
   if ix in before:
    w=before[ix];need(w[:5]==[ix,v,a,sa,sv],'First prefix order mismatch');tag=w[5]
    if tag=='independent intersection template':
     entry=bank[w[6]];physical(entry['proof'],w[7]);proof=(entry['proof'],w[7])
     stage,code,detail=d.check(lib,tableT(*(D.get(x,-1)for x in range(2187))));fills+=1
    elif tag=='conditional geometry exclusion':
     c=context['conditional_exclusions'][w[7]];physical(c['certificate'],c['obstruction'])
     need(c['input_hosts']==fixed+[h],'Early geometry tied to a different host')
     proof=(c['certificate'],c['obstruction']);stage,code,detail=c['global_stage'],c['global_status'],c['global_necessary_checks']
    elif tag=='deferred geometry limit':
     c=context['deferred_individual_cases'][str(ix)];stage,code,detail=c['global_stage'],c['global_status'],c['global_necessary_checks']
    elif tag=='passed both bounded screens':
     need(ix==1177 and old['input_hosts']==fixed+[h],'Unexpected old survivor')
     stage,code,detail=old['global_stage'],old['global_status'],old['global_necessary_checks'];receipt=old['independent_local_replay']
    else:stage,code,detail=w[5:]
   else:
    w=after[ix];need([w['pg_v'],w['pg_a'],w['sign_a'],w['sign_v']]==[v,a,sa,sv],'Suffix order mismatch')
    stage,code,detail=w['stage'],w['code'],w['detail'];receipt=w.get('independent_local_replay')
    if w['classification']=='GEOMETRY_EXCLUSION':
     c=certificates[w['certificate_sha256']];need(sha256(E.canonical(c)).hexdigest()==w['certificate_sha256'],'Certificate digest mismatch')
     physical(c,w['obstruction']);proof=(c,w['obstruction'])
   W.append([v,a,sa,sv,stage,code,detail]);base_stats[stage+':'+str(code)]+=1
   if code:continue
   if receipt is None:
    rebuilt,receipt=d.reconstructed_table(tmp,args.checker,base,fixed+[h]);requiredata=[D.get(x,-1)for x in range(2187)]
    need(rebuilt==requiredata and d.check(lib,tableT(*rebuilt))==(stage,code,detail),'Missing positive reconstruction failed');reconstructed+=1
   need(receipt['vector_hosts']==3 and receipt['every_triangle_class_passes_forced_join_test'],'Unverified accepted host')
   surv.append({'host':h,'independent_local_replay':receipt,'global_necessary_checks':detail})
   if proof:
    c,kind=proof;child=E.ident(fixed+[h]);pruned[child]={'sample':323,'source_commit':E.SOURCE,'wide_commit':'43632892ae860022331c6357198d9d4972ce89c4','first_host_case_id':3,'second_host_case_id':1392,'third_host_case_id':ix,'depth':3,'prefix_sha256':child,'input_hosts':fixed+[h],'certificate':c,'obstruction':kind,'status':'EXCLUDED','ambient_completion_proved':False}
   else:learned.append(ix)
 r.update(unsigned_counts_by_unassigned_orbit={str(k):len(val)for k,val in opts.items()},signed_placements=2820,signed_placements_checked=2820,enumeration_exhausted=True,outcomes=dict(base_stats),witnesses=W,survivors=surv,frozen_assignment_excluded_by_this_orbit=not surv)
 if surv:r['hosts']=fixed+[surv[0]['host']]
 out(outdir/'canonical.json',r);children=E.audit(r,fixed)
 need(len(children)==len(surv),'Incorrect result')
 out(outdir/'pruned.json',pruned)
 out(outdir/'statistics.json',{'sample':323,'first_host_case':3,'second_host_case':1392,'canonical_count':2820,'canonical_outcomes':dict(base_stats),'canonical_positive_count':len(surv),'remaining_after_own_third_geometry':learned,'directly_pruned_among_canonical_positives':len(pruned),'new_canonical_checks_for_previously_geometry_only_rows':fills,'new_independent_positive_reconstructions':reconstructed,'restored_source_sha256':source_sha,'ambient_completion_proved':False})
 print('Reconciled 2820 signed cases',dict(base_stats),'positive',len(surv),'directly pruned',len(pruned),'stronger descendants',learned,flush=True)
