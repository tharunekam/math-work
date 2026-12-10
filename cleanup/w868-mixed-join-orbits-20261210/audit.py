#!/usr/bin/env python3
"""Independent audit of the two recovered numerical quarters and final join ZIP.
Usage: python audit.py DIRECTORY (names w868-q0-recovered.zip, w868-q1-recovered.zip, w868-final-join.zip).
Checks exact independently pinned digests and receipt fields; does not run Lean.
"""
import collections, copy, hashlib, io, json, pathlib, re, sys, zipfile
if not __debug__: raise RuntimeError("Assertions must remain enabled")
BASE=pathlib.Path(sys.argv[1])
SHA=lambda b: hashlib.sha256(b).hexdigest()
COMP='819816b2e0a3bf405af45ae5c7af2491d8f5bee6'
TOOL='leanprover/lean4:v4.33.1'
OLD='072479b1b466a1118e234f51c2b2176a61290d91'
ALLOW={'propext','Classical.choice','Quot.sound'}
SUFFIX={'.olean','.olean.private','.olean.server','.ir'}
FLAGS=['lake','env','lean','-j1','-DautoImplicit=false','-DwarningAsError=true','-DmaxRecDepth=8192','-DmaxHeartbeats=4000000','-Dexponentiation.threshold=1024']
ANCHOR=b'set_option maxRecDepth 8192\n'
REPAIR=ANCHOR+b'set_option synthInstance.maxSize 2048\nset_option synthInstance.maxHeartbeats 200000\n'
PINS={
 'q0':('bef95adbb530e55834fc53b683413444394aff58688d4e479a1ff25874aa3e33','55e231c85df781942e41e739a145202e83173c57',260,61,13,'d1d434ac16c60996f8399255bfc30c06d73155997d0d495aea9c587cedeb7020'),
 'q1':('1641de6bbeedc56cb38ca89a8940bcd726e5a10db3fe35cd8a8eef8cf8c2e87f','3702ed5a9e85e5d25952551e722e42a7e942cfe2',277,28,5,'6fc1af96c3795df4fc13f949cf93af4ea82090077002f59169cfca366ad0c1ba')}
JOIN='84aaa4071117048c7023a4f961dd35cb703e2f0a26d4cda62539b02367a8a0a9'
TABLE='7293cfe2d5eee26f7fa1d958097de5460f2c336dc2b02d4b30686699aae9192c'

def opened(name,digest):
 p=BASE/name
 with p.open('rb') as f: assert hashlib.file_digest(f,'sha256').hexdigest()==digest,name
 z=zipfile.ZipFile(p); assert z.testzip() is None and len(set(z.namelist()))==len(z.namelist())
 return z

def audit_stdout(raw, expected, axioms):
 actual={}
 for line in raw.decode('utf8').splitlines():
  m=re.fullmatch(r"'([^']+)' depends on axioms: \[(.*)\]",line)
  if m:
   assert m[1] not in actual
   actual[m[1]]=[] if not m[2] else m[2].split(', ')
  else:
   m=re.fullmatch(r"'([^']+)' does not depend on any axioms",line)
   if m:
    assert m[1] not in actual
    actual[m[1]]=[]
   elif line.strip(): raise AssertionError('Unexpected strict stdout: '+line[:200])
 assert set(actual)==set(expected) and actual==axioms and all(set(a)<=ALLOW for a in actual.values())
 return len(actual)

def check_compiler(v):
 assert v['compiler']['commit']==COMP and v['compiler']['toolchain']==TOOL

def obj_checks(z,rel,v):
 signatures={}
 for a in v['compiled_artifacts']:
  basename=pathlib.PurePosixPath(a['path']).name
  allowed={pathlib.PurePosixPath(rel).name+s:s for s in SUFFIX}
  assert basename in allowed
  suffix=allowed[basename]; assert suffix not in signatures
  b=z.read('kernel-project/.lake/build/lib/lean/'+rel+suffix)
  assert len(b)==a['bytes'] and SHA(b)==a['sha256']
  signatures[suffix]=a['sha256']
 assert set(signatures)==SUFFIX
 return signatures

out={}; union={}
with opened('w868-final-join.zip',JOIN) as j:
 auth=json.loads(j.read('authenticated-inputs.json')); join=json.loads(j.read('join-result.json'))
 assert join['status']=='ALL_NUMERIC_CORES_KERNEL_VERIFIED' and join['interval']==[0,14664]
 assert not join['graph_result_verified'] and not join['original_root_verified']
 assert join['pins']==auth['pins'] and len(auth['sources'])==len(auth['objects'])==1159
 roots=auth['roots']; cuts=[0,3137,6875,10776,14664]
 for i in range(4): assert (roots[f'q{i}']['start'],roots[f'q{i}']['stop'])==tuple(cuts[i:i+2])
 for side,(digest,head,reused,rebuilt,failed,logged) in PINS.items():
  with opened(f'w868-{side}-recovered.zip',digest) as z:
   old_bytes=z.read('original-manifest.json'); new_bytes=z.read('repaired-manifest.json')
   old={r['module']:r for r in json.loads(old_bytes)['modules']}; new={r['module']:r for r in json.loads(new_bytes)['modules']}
   assert len(old)==len(new)==reused+rebuilt and set(old)==set(new)
   old_run=json.loads(z.read('original-run.json')); new_run=json.loads(z.read('new-receipts/run.json'))
   for v,manifest,commit in [(old_run,old_bytes,OLD),(new_run,new_bytes,head)]:
    check_compiler(v); assert v['git_head']==commit and v['manifest_sha256']==SHA(manifest) and not v['mathlib_used']
   result=json.loads(z.read('recovered-quarter.json')); check_compiler(result)
   assert result['root']==roots[side] and result['old_head']==OLD and result['recovery_head']==head
   assert result['status']==f'RECOVERED_{side.upper()}_KERNEL_VERIFIED'
   assert result['reused_modules']==reused and result['recompiled_modules']==rebuilt and not result['graph_result_verified']
   counts=collections.Counter(); passed=set(); dependencies={}; digests=[]; objects=reports=0
   for name,row in new.items():
    rel=name.replace('.','/'); stem=name.replace('.','-'); old_raw=z.read('prior/receipts/'+stem+'.json'); v0=json.loads(old_raw)
    digests.append(name+' '+SHA(old_raw)+'\n'); assert v0['module']==name and v0['git_head']==OLD and v0['source']['sha256']==old[name]['sha256']
    status=v0['status']; counts[status]+=1
    source=z.read('sources/'+rel+'.lean'); prior=z.read('prior/sources/'+rel+'.lean') if status=='FAILED' else source
    assert SHA(prior)==old[name]['sha256'] and SHA(source)==row['sha256']
    if status=='FAILED':
     assert prior.count(ANCHOR)==1 and source==prior.replace(ANCHOR,REPAIR,1)
     assert row==dict(old[name],sha256=SHA(source),source_commit=head)
    else: assert source==prior and row==old[name]
    if status=='PASSED': prefix='prior/receipts/'; commit=OLD; passed.add(name)
    else: prefix='new-receipts/'; commit=head
    v=json.loads(z.read(prefix+stem+'.json')); check_compiler(v)
    assert v['module']==name and v['git_head']==commit and v['passed'] and v['status']=='PASSED' and v['exit_code']==0 and v['source_identical'] and not v['failures']
    assert v['source']['sha256']==row['sha256'] and v['source']['source_commit']==row['source_commit']
    assert v['command']==FLAGS+['-o','.lake/build/lib/lean/'+rel+'.olean',rel+'.lean']
    assert set(v['allowed_axioms'])==ALLOW and v['expected_declarations']==row['expected_declarations']
    t=source.decode('utf8'); declared=re.findall(r'^#print axioms (\S+)\s*$',t,re.M); assert declared==row['expected_declarations']
    deps=set(re.findall(r'^(?:public )?import (W868Draft\.\S+)\s*$',t,re.M)); assert deps==set(v['dependencies']) and deps<=set(new); dependencies[name]=deps
    raw=z.read(prefix+stem+'.stdout'); assert SHA(raw)==v['stdout_sha256']; reports+=audit_stdout(raw,declared,v['axioms'])
    sig=obj_checks(z,rel,v); objects+=len(sig)
    assert auth['sources'][name]==SHA(source) and auth['objects'][name]==sig
    assert union.setdefault(name,(SHA(source),sig))==(SHA(source),sig)
   assert SHA(''.join(sorted(digests)).encode())==logged
   assert counts=={'PASSED':reused,'FAILED':failed,'BLOCKED':rebuilt-failed}
   assert all(dependencies[n]<=passed for n in passed)
   assert new['W868Draft.NineCatalogueData']['sha256']==TABLE
   receipt=result['ordinary_import_receipt']; assert receipt['passed'] and receipt['exit_code']==0
   raw=receipt['stdout_text'].encode(); assert SHA(raw)==receipt['stdout_sha256']; root_audit=audit_stdout(raw,[roots[side]['theorem']],receipt['axioms'])
   out[side]={'zip_sha256':digest,'entries':len(z.namelist()),'module_count':len(new),'old_receipt_inventory_sha256':logged,'old_status':dict(counts),'source_and_receipt_matches':len(new),'objects':objects,'axiom_reports':reports,'ordinary_import_audits':root_audit}
 # Verify all four new imports in final archive and root scope.
 for v in join['receipts']:
  name=v['module']; stem=name.replace('.','-'); rel=name.replace('.','/'); actual=json.loads(j.read('receipts/'+stem+'.json'))
  assert actual==v and v['passed'] and v['exit_code']==0 and not v['failures'];check_compiler(v)
  raw=j.read('receipts/'+stem+'.stdout'); assert SHA(raw)==v['stdout_sha256']; audit_stdout(raw,v['expected_declarations'],v['axioms'])
  assert SHA(j.read('kernel-project/'+rel+'.lean'))==v['source_sha256']
  assert SHA(j.read('kernel-project/.lake/build/lib/lean/'+rel+'.olean'))==v['public_object_sha256']
 out['join']={'zip_sha256':JOIN,'entries':len(j.namelist()),'final_receipts':len(join['receipts']),'imported_module_count':len(auth['sources']),'q0_q1_unique_modules':len(union),'q0_q1_shared_modules':sum(x['module_count'] for x in out.values())-len(union),'interval':join['interval'],'root':join['root_theorem'],'graph_result_verified':False}
# Fail-closed regression against synthetic corruptions, not a Lean rerun.
negative=0
def rejects(f):
 global negative
 try: f()
 except (AssertionError,KeyError,ValueError): negative+=1
 else: raise AssertionError('Bad fixture was accepted')
for raw in [b"'T' depends on axioms: [sorryAx]\n",b"'U' does not depend on any axioms\n",b"'T' does not depend on any axioms\n'T' does not depend on any axioms\n",b"warning: extra output\n'T' does not depend on any axioms\n"]:
 rejects(lambda: audit_stdout(raw,['T'],{'T':[]}))
assert audit_stdout(b"'T' does not depend on any axioms\n",['T'],{'T':[]})==1
mem=io.BytesIO(); rel='W868Draft/Test'; fixture={'compiled_artifacts':[]}
with zipfile.ZipFile(mem,'w') as f:
 for suffix in sorted(SUFFIX):
  data=suffix.encode(); path='kernel-project/.lake/build/lib/lean/'+rel+suffix
  f.writestr(path,data);fixture['compiled_artifacts'].append({'path':path,'sha256':SHA(data),'bytes':len(data)})
with zipfile.ZipFile(mem) as f:
 assert len(obj_checks(f,rel,fixture))==4
 for kind in ['missing','duplicate','digest','length','path']:
  wrong=copy.deepcopy(fixture)
  if kind=='missing': wrong['compiled_artifacts'].pop()
  elif kind=='duplicate': wrong['compiled_artifacts'].append(wrong['compiled_artifacts'][0])
  elif kind=='digest': wrong['compiled_artifacts'][0]['sha256']='0'*64
  elif kind=='length': wrong['compiled_artifacts'][0]['bytes']+=1
  else: wrong['compiled_artifacts'][0]['path']='Unexpected.olean'
  rejects(lambda: obj_checks(f,rel,wrong))
out['negative_tests']=negative
print(json.dumps(out,indent=2))
