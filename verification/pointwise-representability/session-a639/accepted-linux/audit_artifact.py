import sys,os,json,io,hashlib,base64,zipfile,urllib.request,termios
if sys.stdin.isatty():
 t=termios.tcgetattr(sys.stdin);t[3]&=~termios.ECHO;termios.tcsetattr(sys.stdin,termios.TCSANOW,t)
url=os.environ['ARTIFACT_DOWNLOAD_URL']
data=urllib.request.urlopen(url,timeout=120).read()
digest=hashlib.sha256(data).hexdigest()
assert len(data)==5433113,(len(data),'archive size')
assert digest=='1c42189ed08b83f4f4e6711a407729423666209973857950c9769702f6997a15',digest
z=zipfile.ZipFile(io.BytesIO(data));contents={n:z.read(n) for n in z.namelist() if not n.endswith('/')}
assert 'receipt.json' in contents,list(contents)
r=json.loads(contents['receipt.json'])
assert r['state']=='accepted'
assert r['source_commit']=='2882236bd19b53a7b6a36465e176a75ef3558218'
assert r['harness_git_blob']=='5f7f78b1a376445d10c4678bf241b831f91e4910'
assert r['registered_problem_solved'] is False and r['official_checker_run'] is False and r['external_verifier'] is False
assert r['lean_release_sha256']=='890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235'
assert 'version 4.33.1,' in r['lean_version'] and '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in r['lean_version']
expected=json.loads(r'''{"SunDigitPeelingA639":["mem_surviving","countP_le_one_of_unique","blocked_count_le","surviving_length_lower","surviving_nodup","digit_survivors_bound","digit_survivor_exists","extensions_count","extensions_nodup"],"SunDigitPeelingCompositionA639":["blocked_count_le_sum","surviving_length_lower_sum","survivor_exists_of_sum_lt","advance_count","advance_nodup","mem_advance","complete_count","complete_nodup","mem_complete"],"SunCoreCapacityA639":["coordinate_ratio","product_mono","product_positive","product_ratio","grid_length","grid_vector_length","grid_nodup","rectangle_count","rectangle_ratio","scaled_sum_bound","normalized_survivor_exists","normalized_survivor_count","cartesian_survivor_count","cartesian_survivor_exists"],"SunPeelingCertificateA639":["checkSegment_append","peeling_verified","table_sizes","digit_budgets","every_digit_has_spare","exact_charge_total","exact_period","core_period","all_table_moduli_divide","core_moduli_divide","exact_axis_lower_bounds","core_budget_identity","core_budget_strict","exact_restoration_factor","positive_bound"]}''')
names=[m+'.'+n for m,ns in expected.items() for n in ns]
assert len(names)==47 and r['audit_names']==names and set(r['named_axioms'])==set(names)
assert r['expected_public_theorem_count']==47
blobs=['925148f7370baccb6462eda6c03a0ba145653bdd','2a8d5644bc89394222f6fc45bf3abfc38eca7f77','6051b4aaed6da6dff3dc43c63834c9f6b0984c54','31e34dbb582fbcb5bdc3c6e7d263b9905ffbdc1f']
modules=['lemmas.'+m for m in expected]
assert r['source_order']==modules and [s['module'] for s in r['sources']]==modules
def sha(b):return hashlib.sha256(b).hexdigest()
def blob(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
for n,s in enumerate(r['sources'],1):
 raw=contents['project/'+s['path']]
 assert blob(raw)==blobs[n-1]
 assert sha(raw)==s['sha256']
 assert s['fresh_kernel_replay']=='passed'
 assert sha(contents['project/'+s['path'][:-5]+'.olean'])==s['olean_sha256']
 assert contents['compile-'+str(n)+'.stdout']==b'' and contents['compile-'+str(n)+'.stderr']==b''
 marker='replaying '+s['module']+' with --fresh'
 assert marker in contents['fresh-kernel-replay-'+str(n)+'.stdout'].decode()
 assert contents['fresh-kernel-replay-'+str(n)+'.stderr']==b''
for c in r['commands']:
 assert c['exit_code']==0,c
 assert sha(contents[c['stdout']])==c['stdout_sha256']
 assert sha(contents[c['stderr']])==c['stderr_sha256']
for path,d in r['compiled_objects'].items():assert sha(contents['project/'+path])==d
for name in names:
 a=r['named_axioms'][name]
 assert set(a['axioms'])<={'propext','Classical.choice','Quot.sound'}
 assert a['type_messages']
 assert a['report'].startswith("'"+name+"'")
audit_lines=['prelude']+['import '+m for m in modules]+['']
for name in names:audit_lines.extend(['#check @_root_.'+name,'#print axioms _root_.'+name])
assert contents['project/SunA639AxiomAudit.lean']==('\n'.join(audit_lines)+'\n').encode()
messages=[json.loads(l) for l in contents['named-axiom-audit.stdout'].decode().splitlines() if l.strip()]
assert not [m for m in messages if m.get('severity') in ['error','warning']]
for name in names:assert sum(m.get('data')==r['named_axioms'][name]['report'] for m in messages)==1
assert blob(contents['committed-harness.stdout'])==r['harness_git_blob']
assert r['lean_binary_sha256']=='e8baaa71855a616dc351028f3ad2200051b0671f423a1696a100e809302d5550'
assert r['leanchecker_binary_sha256']=='84bc3e7cd6efa5bfecd1e7c37571fed9428fb2b3e16da0ddf62f2163573486d0'
summary={'state':'independently_audited_accepted','archive_bytes':len(data),'archive_sha256':digest,'archive_git_blob':blob(data),'file_count':len(contents),'receipt_sha256':sha(contents['receipt.json']),'receipt_bytes':len(contents['receipt.json']),'source_commit':r['source_commit'],'harness_git_blob':r['harness_git_blob'],'source_bindings':[{k:s[k] for k in ['path','module','sha256','olean_sha256','fresh_kernel_replay']}|{'git_blob':blobs[i]} for i,s in enumerate(r['sources'])],'lean_version':r['lean_version'],'named_theorems':len(names),'all_command_exits_zero':True,'all_raw_command_hashes_match':True,'all_compiled_objects_match':True,'strict_compile_stdout_stderr_empty':True,'approved_axioms_only':True,'fresh_kernel_modules':modules,'commands':[{'stdout':c['stdout'],'exit_code':c['exit_code'],'seconds':c['seconds']} for c in r['commands']],'registered_problem_solved':False,'official_checker_run':False,'external_verifier':False}
contents['independent-audit-summary.json']=(json.dumps(summary,indent=2)+'\n').encode()
b64=base64.b64encode(data).decode()
print('A639_READY '+json.dumps(summary),flush=True)
for line in sys.stdin:
 try:
  req=json.loads(line)
  if req['op']=='get':
   name=req['name'];print('A639_TEXT '+json.dumps({'name':name,'text':contents[name].decode('utf-8'),'sha256':sha(contents[name]),'git_blob':blob(contents[name])}),flush=True)
  elif req['op']=='part':
   start=req['start'];end=min(start+req.get('size',60000),len(b64));print('A639_PART '+json.dumps({'start':start,'end':end,'total':len(b64),'data':b64[start:end]}),flush=True)
  elif req['op']=='names':print('A639_NAMES '+json.dumps([{'name':n,'bytes':len(v),'sha256':sha(v),'git_blob':blob(v)} for n,v in contents.items()]),flush=True)
  elif req['op']=='quit':break
 except Exception as e:print('A639_ERROR '+json.dumps({'type':type(e).__name__,'message':str(e)}),flush=True)
