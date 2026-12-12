#!/usr/bin/env python3
"""Static exact-delta review; no Lean execution, staging or peer modifications."""
from pathlib import Path
import ast, collections, datetime, difflib, hashlib, json, re
ROOT=Path('/workspace/scratch/68e06c5b6da3')
P=ROOT/'math-work/verification/e107-reduced-9538/session-n2xr/canonical-interface/native-prefix-fix-v2'
OUT=Path(__file__).resolve().parent
OLD=ROOT/'math-work/verification/e107-reduced-9538/session-n2xr/canonical-interface/stock-native-run-48927655229/auth'
def fp(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def js(p):return json.loads(p.read_bytes())
def needs(tree):return [ast.dump(n,include_attributes=False) for n in ast.walk(tree) if isinstance(n,ast.Call) and isinstance(n.func,ast.Name) and n.func.id=='need']
before={p.name:fp(p.read_bytes()) for p in P.iterdir() if p.is_file()}
index=js(P/'FIX_INDEX.json')
assert fp((P/'FIX_INDEX.json').read_bytes())['sha256']=='d2d5df4649853f191f2e3c09d9c4c2edfce8f43fd4524e860a04ce4e948ef2bc'
assert len(index['files'])==11
for row in index['files']:assert fp((P/row['path']).read_bytes())=={k:row[k] for k in ['bytes','sha256','git_blob']}
old=(P/'before-check.py').read_text();new=(P/'check.py').read_text()
assert old.encode()==(OLD/'source-check.py').read_bytes()
assert fp(new.encode())=={'bytes':29385,'sha256':'883173983df1491ab361b856927306990c03417d5b51260fb5d2ecf41ac010ee','git_blob':'bd62e44ec28d9456d430e83503c3c3f63410592a'}
a=old.splitlines(keepends=True);b=new.splitlines(keepends=True)
ops=difflib.SequenceMatcher(None,a,b,autojunk=False).get_opcodes()
changes=[x for x in ops if x[0]!='equal']
assert len(changes)==2 and all(x[0]=='insert' for x in changes)
reconstructed=b[:]
for tag,i1,i2,j1,j2 in reversed(changes):del reconstructed[j1:j2]
assert ''.join(reconstructed)==old
inserts=[''.join(b[j1:j2]) for _,_,_,j1,j2 in changes]
assert 'summary["native_canonical_inputs"] = seeded' in inserts[0]
assert 'canonical_modules.isdisjoint(candidate_modules)' in inserts[0]
assert 'len(canonical) == len(canonical_modules) == 6' in inserts[0]
assert 'stock_record = summary["stock"]["leaf"]["modules"][module]' in inserts[0]
assert 'fingerprint(destination) == identity == fingerprint(original)' in inserts[0]
assert 'sidecars(native_primary) == original_objects' in inserts[0]
assert 'sidecars(Path(record["stock_path"])) == sidecars(Path(record["native_path"]))' in inserts[1]
assert 'record["source"] == source_pin(row)' in inserts[1]
old_ast=ast.parse(old);new_ast=ast.parse(new)
assert not (collections.Counter(needs(old_ast))-collections.Counter(needs(new_ast)))
old_fns={n.name:ast.dump(n,include_attributes=False) for n in ast.walk(old_ast) if isinstance(n,ast.FunctionDef) and n.name!='main'}
new_fns={n.name:ast.dump(n,include_attributes=False) for n in ast.walk(new_ast) if isinstance(n,ast.FunctionDef) and n.name!='main'}
assert old_fns==new_fns
assert 'need(not list(primary.parent.glob(primary.stem + ".olean*")), "Preexisting new native object")' in new
request=js(P/'request.json')
assert (P/'request.json').read_bytes()==(OLD/'source-request.json').read_bytes()
assert (P/'e107-canonical-n2xr.yml').read_bytes()==(OLD/'source-workflow.yml').read_bytes()
canonical=request['canonical'];stages=request['stages']
canonical_names={r['module'] for r in canonical};candidate_names={r['module'] for r in stages}|{request['audit']['module']}
assert len(canonical)==len(canonical_names)==6 and canonical_names.isdisjoint(candidate_names)
assert len(candidate_names)==4 and all(re.fullmatch(r'[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*',n) and n.startswith('OMAReductions.') for n in canonical_names)
terminal=js(ROOT/'e64-publication-review/continued-session/e107-terminal-review/independent-terminal-review.json')
assert terminal['complete'] is False and terminal['stock_sequence_independently_authenticated'] is True
assert stages[0]['imports']==[terminal['genuine_stock_ancestor']['module']]
assert terminal['genuine_stock_ancestor']['module'] in canonical_names
missing_suffix=terminal['genuine_stock_ancestor']['module'].replace('.','/')+'.olean'
assert terminal['missing_build_object'].endswith('/native/build/'+missing_suffix)
old_auth=(P/'before-audit_artifact.py').read_text();new_auth=(P/'audit_artifact.template.py').read_text()
assert old_auth.encode()==(OLD/'audit_artifact.py').read_bytes()
assert fp(new_auth.encode())['sha256']=='5b1490f8bc9c7c5dd788a7e90127024668af8f69ef87e185a29ce62c53c0947d'
reversed_auth=new_auth
mapping=[('RUN = 0','RUN = 48927655229'),('JOB = 0','JOB = 150481961683'),
 ('HEAD = "0000000000000000000000000000000000000000"','HEAD = "ace555e7ad78ce0b9d2025b13e1110d0c7f396b2"'),
 ('883173983df1491ab361b856927306990c03417d5b51260fb5d2ecf41ac010ee','e448796808f2021c21bd1be38839eaceddef00062f41e16e174cd932bdf2faf8')]
for left,right in mapping:
 assert reversed_auth.count(left)==1
 reversed_auth=reversed_auth.replace(left,right,1)
name_line='NAME = re.compile(r"[A-Za-z_][A-Za-z0-9_]*(?:\\.[A-Za-z_][A-Za-z0-9_]*)*")\n'
assert reversed_auth.count(name_line)==1;reversed_auth=reversed_auth.replace(name_line,'',1)
start=reversed_auth.index('            canonical = request["canonical"]\n')
end=reversed_auth.index('            audit = request["audit"]\n',start)
added_audit=reversed_auth[start:end]
assert needs(ast.parse('def f():\n'+added_audit)) and len(needs(ast.parse('def f():\n'+added_audit)))==5
for fragment in ['canonical_modules.isdisjoint(candidate_modules)','set(seeded) == canonical_modules','NAME.fullmatch(module)','seeded[module] == expected_seed','object_set("native/build/" + rel) == original_objects']:
 assert fragment in added_audit
reversed_auth=reversed_auth[:start]+reversed_auth[end:]
def known_block(text):
 start=text.index('            known = {r["module"]:')
 end=text.index('            expected_labels = ',start)
 return start,end,text[start:end]
s,e,knew=known_block(reversed_auth);_,_,kold=known_block(old_auth)
assert '"native/build/"' in knew and 'str(build /' in knew
assert '"stock-modules/"' in kold and 'str(formal_root / ".lake/build/lib/lean" /' in kold
reversed_auth=reversed_auth[:s]+kold+reversed_auth[e:]
assert reversed_auth==old_auth
old_auth_ast=ast.parse(old_auth);new_auth_ast=ast.parse(new_auth)
assert len(needs(old_auth_ast))==95 and len(needs(new_auth_ast))==100
assert not(collections.Counter(needs(old_auth_ast))-collections.Counter(needs(new_auth_ast)))
old_helpers={n.name:ast.dump(n,include_attributes=False) for n in old_auth_ast.body if isinstance(n,ast.FunctionDef) and n.name!='main'}
new_helpers={n.name:ast.dump(n,include_attributes=False) for n in new_auth_ast.body if isinstance(n,ast.FunctionDef) and n.name!='main'}
assert old_helpers==new_helpers and len(old_helpers)==6
constants={n.targets[0].id:ast.literal_eval(n.value) for n in new_auth_ast.body if isinstance(n,ast.Assign) and isinstance(n.targets[0],ast.Name) and n.targets[0].id in ['RUN','JOB','HEAD','ATTEMPT','WORKFLOW','PINS']}
assert constants['RUN']==constants['JOB']==0 and constants['HEAD']=='0'*40
assert constants['ATTEMPT']==1 and constants['WORKFLOW']==450683867
assert constants['PINS']['source-check.py']==fp(new.encode())['sha256']
assert constants['PINS']['source-request.json']==fp((P/'request.json').read_bytes())['sha256']
assert constants['PINS']['source-workflow.yml']==fp((P/'e107-canonical-n2xr.yml').read_bytes())['sha256']
after={p.name:fp(p.read_bytes()) for p in P.iterdir() if p.is_file()};assert after==before
report={'schema':'e107-independent-native-prefix-repair-review-v2','session_id':'sess-20261211-2304-n2xr','reviewer':'/root/submission_review',
 'reviewed_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'status':'PASS_EXACT_BOUNDED_PREFIX_FIX_AND_INERT_AUDITOR_REVIEW',
 'files':before,'driver':fp(new.encode()),'auditor_template':fp(new_auth.encode()),'driver_insertions':[{'new_start_line':x[3]+1,'new_end_line':x[4],'identity':fp(s.encode())} for x,s in zip(changes,inserts)],
 'all_original_driver_bytes_outside_two_insertions_preserved':True,'all_driver_helper_ASTs_unchanged':True,
 'all_original_driver_need_calls_retained':True,'original_driver_need_calls':len(needs(old_ast)),'new_driver_need_calls':len(needs(new_ast)),
 'request_workflow_source_pins_flags_timeouts_type_and_axiom_contracts_unchanged':True,
 'copied_module_count':6,'canonical_modules':sorted(canonical_names),'candidate_audit_modules_disjoint':True,
 'candidate_objects_copied_or_reused':False,'candidate_fresh_object_requirement_preserved':True,
 'copy_identity_checks':['Original canonical source equals pinned upstream source and final stock source record.','Original .olean* sidecar set equals final accepted stock object record.','Every native destination is fresh; each copied byte fingerprint equals the untouched original.','Entire copied sidecar inventory equals the original.','All original sources, original objects and copied objects are rechecked after the unchanged four native compiler/kernel pairs.'],
 'addresses_authenticated_missing_object':terminal['missing_build_object'],'genuine_object':terminal['genuine_stock_ancestor'],
 'auditor_original_need_calls':95,'auditor_new_need_calls':100,'all_original_need_calls_retained':True,
 'auditor_added_checks':5,'auditor_helpers_unchanged':list(old_helpers),'auditor_reversal_after_explicit_bindings_seed_validation_and_mapping_is_byte_exact':True,
 'auditor_unbound':{'RUN':0,'JOB':0,'HEAD':'0'*40},'run_bound_after_activation_required':True,
 'peer_input_fingerprints_unchanged':True,'new_lean_execution':False,'complete_native_acceptance':False,'full_990_proved':False,
 'limits':['This is a static review of the bounded staging repair; its effectiveness remains subject to the single authorized complete recheck.','Only canonical ancestor objects may be copied. Candidate and generated audit objects must still be produced by the unchanged strict compilers and replayed by leanchecker.','The auditor must be bound to the actual immutable worker/run/job with a constant-only binding diff before its terminal result can authenticate anything.','No source, active workflow, claim, remote ref or run was modified by this reviewer.']}
(OUT/'independent-review.json').write_text(json.dumps(report,indent=2,ensure_ascii=False)+'\n')
print(json.dumps({'status':report['status'],'driver_insertions':2,'canonical_modules':6,'old_new_driver_need_calls':[report['original_driver_need_calls'],report['new_driver_need_calls']],'old_new_auditor_need_calls':[95,100]},indent=2))
