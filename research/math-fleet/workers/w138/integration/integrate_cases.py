"""Build the exact seven-file reduction tree and close the registered seven-sign theorem."""
from pathlib import Path
import argparse,hashlib,json,os,re,subprocess,time,sys
from datetime import datetime,timezone
PARENT='Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H3.R1.H3.R2.H1'
PRIMARY=PARENT+'.R1'
SECONDARY=PRIMARY+'.H2.R1'
CASES={'CaseFF':PRIMARY+'.H1','CaseFTFalse':SECONDARY+'.H1','CaseFTTrue':SECONDARY+'.H2','CaseTF':PRIMARY+'.H3','CaseTT':PRIMARY+'.H4'}
H=lambda b:hashlib.sha256(b).hexdigest()
B=lambda b:hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def ns(s):return 'OMA.R_'+s.replace('.','_')
def target(c):
 family,leaf=c.rsplit('.',1)
 return ns(family)+'.'+leaf
def module(r):return 'OMAReductions.R_'+r.replace('.','_')
def stage(base,packet,stage,out):
 stage.mkdir(parents=True,exist_ok=True);out.mkdir(exist_ok=True)
 (stage/'OMAReductions').mkdir(exist_ok=True)
 recorded=json.loads((packet/'manifest.json').read_text())
 sources={};order=[]
 for row in recorded['inputs']:
  p=row['path'];origin=base if row['origin']=='upstream' else packet
  b=(origin/p).read_bytes();assert H(b)==row['sha256'] and B(b)==row['blob'],p
  sources[p]=b
  if p.startswith('reductions/'):
   code=module(Path(p).stem);dest=stage/(code.replace('.','/')+'.lean');dest.write_bytes(b);order.append(code)
 for name,c in CASES.items():
  p='proofs/'+c+'.lean';s=sources[p].decode()
  lines=s.splitlines(keepends=True);begin=next(j for j,l in enumerate(lines) if l.startswith('namespace '))
  assert all(l.startswith('import ') or l.startswith('/-!') or not l.strip() or l.strip().endswith('-/') or l.startswith('Finite ') or l.startswith('--') for l in lines[:begin]),p
  assert s.count('theorem OMA.solution : '+target(c)+' := by')==1
  assert '_root_.W' not in s and 'namespace _root_' not in s
  wrapped=''.join(lines[:begin])+f'namespace W138{name}\n\n'+''.join(lines[begin:]).replace('theorem OMA.solution :','theorem closed :',1)+f'\nend W138{name}\n\n#print axioms W138{name}.closed\n'
  (stage/(name+'.lean')).write_text(wrapped)
  order.append(name)
 parent=target(PARENT)
 final='\n'.join('import '+name for name in CASES)+'\n\n/-! Complete finite seven-sign Erdős 107 case, with all subcases discharged. -/\n\n'
 final+=f'theorem W138Complete.solution : {parent} :=\n  {ns(PRIMARY)}.main W138CaseFF.closed\n    ({ns(SECONDARY)}.main W138CaseFTFalse.closed W138CaseFTTrue.closed)\n    W138CaseTF.closed W138CaseTT.closed\n\n'
 final+=f'example : {parent} := W138Complete.solution\n\n#print axioms W138Complete.solution\n'
 (stage/'Complete.lean').write_text(final);order.append('Complete')
 m=dict(order=order,canonical_root=parent,sources=recorded['inputs'],generated={m:H((stage/(m.replace('.','/')+'.lean')).read_bytes()) for m in order})
 (out/'staging.json').write_text(json.dumps(m,indent=2)+'\n');(stage/'build-order.json').write_text(json.dumps(order)+'\n')
def check(stage,out,compiler):
 order=json.loads((stage/'build-order.json').read_text());(out/'OMAReductions').mkdir(exist_ok=True)
 allowed={'propext','Classical.choice','Quot.sound'};results={};started=datetime.now(timezone.utc).isoformat()
 for module_name in order:
  p=module_name.replace('.','/');file=stage/(p+'.lean');obj=out/(p+'.olean')
  ancestor=module_name.startswith('OMAReductions.') and module_name not in [module(PRIMARY),module(SECONDARY)]
  cmd=[compiler,'-j1','-DautoImplicit=false']+([] if ancestor else ['-DwarningAsError=true'])+['--json','--root='+str(stage),'-o',str(obj),str(file)]
  begin=time.monotonic();log=out/(module_name+'.log')
  with log.open('wb') as f:
   try:r=subprocess.run(cmd,stdout=f,stderr=subprocess.STDOUT,timeout=2200);rc=r.returncode
   except subprocess.TimeoutExpired:rc=124
  data=log.read_bytes();errors=[];warnings=[];audits=[]
  for l in data.splitlines():
   try:d=json.loads(l)
   except ValueError:continue
   if d.get('severity')=='error':errors.append(d.get('data'))
   if d.get('severity')=='warning':warnings.append(d.get('data'))
   message=d.get('data','')
   hit=re.search(r'depends on axioms: \[([^\]]*)\]',message)
   if hit:audits.append([x.strip() for x in hit[1].split(',') if x.strip()])
   elif 'does not depend on any axioms' in message:audits.append([])
  ok=rc==0 and obj.exists() and not errors and (ancestor or not warnings)
  if module_name in CASES or module_name=='Complete':ok=ok and len(audits)==1 and set(audits[0])<=allowed
  results[module_name]=dict(accepted=ok,command=cmd,exit=rc,seconds=round(time.monotonic()-begin,3),source_sha256=H(file.read_bytes()),log_sha256=H(data),audits=audits,warnings=warnings,errors=errors)
  receipt=dict(started=started,registered_type=target(PARENT),unconditional=bool(results.get('Complete',{}).get('accepted')),modules=results)
  (out/'integrated-receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')
  print(module_name,rc,ok,audits,flush=True)
  if not ok: print(data[-3500:].decode(errors='replace'),flush=True);return 1
 return 0
if __name__=='__main__':
 mode=sys.argv[1]
 if mode=='stage':stage(*(Path(x) for x in sys.argv[2:]))
 elif mode=='check':raise SystemExit(check(Path(sys.argv[2]),Path(sys.argv[3]),sys.argv[4]))
 else:raise ValueError(mode)
