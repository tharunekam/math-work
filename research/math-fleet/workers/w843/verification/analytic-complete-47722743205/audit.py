"""Verify all original per-module Lean outputs and object digests without reusing job status."""
from hashlib import sha256
from pathlib import Path
from zipfile import ZipFile, ZIP_DEFLATED
import json,re
d=Path(__file__).resolve().parent;raw=(d/'original.zip').read_bytes()
digest=lambda b:sha256(b).hexdigest()
assert digest(raw)=='a1a456cb8974e69f50c0c625b79a16d1e29b72b9d2bfe7a6d19afdf5a76b53ee'
standard={'propext','Classical.choice','Quot.sound'}
def lean_tokens(raw):
 text=raw.decode()
 out=[];i=0;depth=0
 while i<len(text):
  if depth:
   if text.startswith('/-',i):depth+=1;i+=2
   elif text.startswith('-/',i):depth-=1;i+=2
   else:i+=1
  elif text.startswith('/-',i):depth=1;i+=2
  elif text.startswith('--',i):
   j=text.find('\n',i);i=len(text)if j<0 else j
  elif text[i]=='"':
   i+=1
   while i<len(text):
    if text[i]=='\\':i+=2
    elif text[i]=='"':i+=1;break
    else:i+=1
  else:out.append(text[i]);i+=1
 assert depth==0
 return ''.join(out).encode()
with ZipFile(d/'original.zip')as z:
 assert z.testzip() is None
 k=json.loads(z.read('kernel.json'));assert k['exit']==0 and len(k['modules'])==50
 assert k['worker']=='e2131d0676bf7e44e1bb9e6fedb1e9c834cc2c7e' and k['provider']=='b6152785cc500eb1cb893d6799883d1f5aaff41b'
 assert k['mathlib']=='0df444a360eaa60ab8c11dca51a86af692955474' and '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in k['lean']
 modules=[];source_count=0
 for m in k['modules']:
  name=m['name'];path=name.replace('.','/')
  log=z.read(name+'.log');obj=z.read('objects/'+path+'.olean')
  assert m['exit']==0 and digest(log)==m['stdout_sha256'] and digest(obj)==m['object_sha256'],name
  allowed=name in ['OMAReductions.R_Erdos687_erdos_687_parts_iii_R3_H1_R1','OMAReductions.R_Erdos687_erdos_687_parts_iii_R3_H1_R1_H1_R1']
  assert (m['warnings']==1 if allowed else m['warnings']==0),name
  source='sources/'+path+'.lean'
  if source in z.namelist():
   data=z.read(source);assert digest(data)==m['source_sha256'],name;source_count+=1
   code=lean_tokens(data)
   assert not re.search(rb'(?m)^\s*(?:axiom|opaque)\b',code)
   assert not re.search(rb'\b(?:sorry|admit)\b',code)
  for ident,reported in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",log.decode()):
   axioms=set(re.findall(r'[A-Za-z_][\w.]*',reported));assert axioms<=standard
   if ident in k['axioms']:assert axioms==set(k['axioms'][ident]),ident
  modules.append(m)
 for n,a in k['axioms'].items():assert set(a)<=standard,n
 assert {'Fleet687.ClassicalGap.registered_gap','Fleet687.ClassicalGap.registered_mass'}<=k['axioms'].keys()
 side=json.loads(z.read('sidecar/receipt.json'));assert side['exit']==0 and not z.read('sidecar/raw.stderr') and side['object_sha256']==digest(z.read('sidecar/QuotaBundle.olean')) and set(side['axioms'])==standard
 diagnosis=json.loads(z.read('source-closure-summary.json'))
 assert diagnosis['exit']==1 and b'cannot use `import all` without `module`' in z.read('source-closure.log')
 selected=[n for n in z.namelist() if n.endswith(('.json','.txt','.log','.stdout','.stderr','.lean')) and 'cache' not in n]
 with ZipFile(d/'receipts-and-sources.zip','w',ZIP_DEFLATED,compresslevel=9)as save:
  for n in sorted(selected):save.writestr(n,z.read(n))
 proof={'status':'KERNEL_ACCEPTED_50_MODULES','run':47722743205,'job':146313932460,'worker':k['worker'],'original':{'artifact':16023962440,'bytes':len(raw),'sha256':digest(raw)},'lean':k['lean'],'mathlib':k['mathlib'],'provider':k['provider'],'registered_type':k['registered_type'],'canonical':k['canonical'],'source_objects_rechecked':source_count,'axiom_audits':k['axioms'],'modules':modules,'sidecar':side,'warnings':[{'module':m['name'],'count':m['warnings'],'origin':'unchanged canonical import'}for m in modules if m['warnings']], 'independent_source_closure':{'exit':1,'diagnosis':'The optional meta-program requires the module directive before import all. Its report is separate from the 50 accepted source modules.'},'receipt_archive':{'sha256':digest((d/'receipts-and-sources.zip').read_bytes()),'files':len(selected),'bytes':(d/'receipts-and-sources.zip').stat().st_size}}
 (d/'verified.json').write_text(json.dumps(proof,indent=2)+'\n')
 print(json.dumps({'modules':len(modules),'source_objects':source_count,'audits':len(k['axioms']),'receipt':proof['receipt_archive'],'final':modules[-1]}))
