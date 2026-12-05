"""Reconstruct a compulsory next orbit, persist every 128 placements and audit survivors."""
from pathlib import Path
import argparse,importlib.util,sys,subprocess,json,tempfile
from itertools import product
from hashlib import sha256
from collections import Counter
P=argparse.ArgumentParser(description=__doc__)
for n in ('canonical','scope','hosts','checker','output-directory'):P.add_argument('--'+n,type=Path,required=True)
args=P.parse_args();sys.path.insert(0,str(args.scope.resolve()))
import extend as E
def need(x,why):
 if not x:raise ValueError(why)
def read(p):return json.loads(p.read_bytes())
def save(p,doc):
 buf=E.canonical(doc)+b'\n'
 if p.exists():need(p.read_bytes()==buf,'Conflicting saved data')
 else:
  temp=p.with_suffix('.pending');temp.write_bytes(buf);temp.replace(p)
a=args;source=importlib.util.spec_from_file_location('canonical_orbits',a.canonical/'screen-one-bose-orbit.py')
d=importlib.util.module_from_spec(source);source.loader.exec_module(d)
initial=read(a.hosts);hosts=initial['hosts'];root=E.ident(hosts)
need(initial['sample']==323 and len(hosts)>=3 and E.ident(hosts[:2])=='3faa163bb92e58c7d12bde071a6a0d5ebf00ac8941bb76550707fe795fe0a9e7','Unexpected focused subtree')
need(sha256(a.checker.read_bytes()).hexdigest()=='9fbfb6803f5eccec9aedb331b36b5b53115e0ca432a5ed960a492ec2bf4a3862','Unexpected checker binary')
out=a.output_directory;out.mkdir(exist_ok=True,parents=True);final=out/'canonical.json'
if final.exists():
 r=read(final);E.audit(r,hosts);print('RESTORED COMPLETE',root,len(r['witnesses']),flush=True);sys.exit(0)
with tempfile.TemporaryDirectory(dir=out)as td:
 t=Path(td);bf=t/'base.json';hf=t/'fixed.json';save(bf,d.make_base(323));save(hf,hosts)
 g,opts=d.options_after(bf,hosts);i=min(opts,key=lambda j:(len(opts[j]),j));choices=sorted(opts[i],key=lambda v:(v[3],v[4]))
 save(out/'domain.json',{'sample':323,'prefix_sha256':root,'fixed_hosts':hosts,'selected_orbit':i,'signed_placements':4*len(choices),'signed_interval_size':128,'source_commit':E.SOURCE,'ambient_completion_proved':False})
 outcomes=Counter();rows=[];surv=[];sha={}
 for a0 in (list(range(0,len(choices),32))or[0]):
  b=min(a0+32,len(choices));f=out/f'signed-{4*a0:05d}-{4*b:05d}.json'
  if f.exists():part=read(f)
  else:
   d.options_after=lambda a,b0:(g,{i:choices[a0:b]})
   part=json.loads(E.canonical(d.screen(323,hf,0,a.checker)))
   part['durable_interval']={'node':root,'signed_range':[4*a0,4*b],'source_commit':E.SOURCE,'trigger_commit':initial['source_commit'],'run_id':None,'attempt':None}
   save(f,part)
  expected=[[v,h,sa,sv]for _,_,_,v,h in choices[a0:b]for sa,sv in product((0,1),repeat=2)]
  need(part['input_host_sha256']==root and part['selected_orbit_zero_based']==i and part['durable_interval']['signed_range']==[4*a0,4*b] and [w[:4]for w in part['witnesses']]==expected,'Corrupt restored interval')
  need(Counter(w[4]+':'+str(w[5])for w in part['witnesses'])==part['outcomes'] and len(part['survivors'])==part['outcomes'].get('survived:0',0),'Bad interval outcomes')
  sha[f.name]=sha256(f.read_bytes()).hexdigest();outcomes.update(part['outcomes']);rows+=part['witnesses'];surv+=part['survivors']
 result=dict(part);result.pop('durable_interval');result.pop('hosts',None)
 result.update(unsigned_counts_by_unassigned_orbit={str(j):len(c)for j,c in opts.items()},signed_placements=4*len(choices),signed_placements_checked=len(rows),enumeration_exhausted=True,outcomes=dict(outcomes),witnesses=rows,survivors=surv,frozen_assignment_excluded_by_this_orbit=not surv,local_interval_sha256=sha)
 if surv:result['hosts']=hosts+[surv[0]['host']]
 E.audit(result,hosts);save(final,result)
 print('COMPLETE',root,i,len(rows),len(surv),outcomes,flush=True)
