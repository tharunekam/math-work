import pathlib,subprocess,os,json,time,hashlib,sys,re
root=pathlib.Path('/workspace/scratch/3f1898b75758/sun-project')
leanroot=pathlib.Path('/workspace/scratch/3f1898b75758/runtime/lean-4.33.1-linux')
env=dict(os.environ,LEAN_PATH=str(root),PATH=str(leanroot/'bin')+':'+os.environ['PATH'])
names=json.loads(r'''{"SunDigitPeelingA639":["mem_surviving","countP_le_one_of_unique","blocked_count_le","surviving_length_lower","surviving_nodup","digit_survivors_bound","digit_survivor_exists","extensions_count","extensions_nodup"],"SunDigitPeelingCompositionA639":["blocked_count_le_sum","surviving_length_lower_sum","survivor_exists_of_sum_lt","advance_count","advance_nodup","mem_advance","complete_count","complete_nodup","mem_complete"],"SunCoreCapacityA639":["coordinate_ratio","product_mono","product_positive","product_ratio","grid_length","grid_vector_length","grid_nodup","rectangle_count","rectangle_ratio","scaled_sum_bound","normalized_survivor_exists","normalized_survivor_count","cartesian_survivor_count","cartesian_survivor_exists"]}''')
flags=['-DwarningAsError=true','-DElab.async=false','-DmaxHeartbeats=4000000','-DmaxRecDepth=4096','--json']
allreceipts=[]
for module,theorems in names.items():
 logs=root/'receipts'/module/'audit-fresh';logs.mkdir(parents=True,exist_ok=True)
 source=root/'lemmas'/(module+'.lean');b=source.read_bytes()
 audit='prelude\nimport lemmas.'+module+'\n\n'
 expected=[]
 for theorem in theorems:
  full=module+'.'+theorem;expected.append(full);audit+='#check @_root_.'+full+'\n#print axioms _root_.'+full+'\n'
 auditpath=logs/'AxiomAudit.lean';auditpath.write_text(audit)
 for kind,cmd in [('axioms',[str(leanroot/'bin/lean'),*flags,str(auditpath)]),('fresh-kernel',[str(leanroot/'bin/leanchecker'),'--fresh','--verbose','lemmas.'+module])]:
  t=time.time()
  try:
   r=subprocess.run(cmd,cwd=root,env=env,stdout=subprocess.PIPE,stderr=subprocess.PIPE,timeout=900);exitcode=r.returncode;out=r.stdout;err=r.stderr
  except subprocess.TimeoutExpired as e:
   exitcode=124;out=e.stdout or b'';err=e.stderr or b''
  (logs/(kind+'.stdout')).write_bytes(out);(logs/(kind+'.stderr')).write_bytes(err)
  receipt=dict(kind=kind,module='lemmas.'+module,command=cmd,source_sha256=hashlib.sha256(b).hexdigest(),source_git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),exit_code=exitcode,seconds=round(time.time()-t,3),stdout_bytes=len(out),stderr_bytes=len(err),stdout_sha256=hashlib.sha256(out).hexdigest(),stderr_sha256=hashlib.sha256(err).hexdigest())
  if kind=='axioms':
   messages=[json.loads(line) for line in out.decode().splitlines() if line.strip()]
   parsed={}
   for msg in messages:
    m=re.fullmatch(r"'([^']+)' depends on axioms: \[(.*?)\]",msg.get('data',''),re.S)
    if m:parsed[m.group(1)]=[s.strip() for s in m.group(2).split(',') if s.strip()]
    m0=re.fullmatch(r"'([^']+)' does not depend on any axioms",msg.get('data',''),re.S)
    if m0:parsed[m0.group(1)]=[]
   receipt['expected_names']=expected;receipt['parsed_axioms']=parsed
   receipt['names_match']=set(parsed)==set(expected)
   receipt['axioms_approved']=all(set(v)<={'propext','Classical.choice','Quot.sound'} for v in parsed.values()) and receipt['names_match']
   receipt['error_or_warning_messages']=[m for m in messages if m.get('severity') in ['error','warning']]
   if not receipt['axioms_approved']:print('AXIOM_PARSE_DIAGNOSTIC',out.decode(),flush=True)
  (logs/(kind+'.json')).write_text(json.dumps(receipt,indent=2)+'\n');allreceipts.append(receipt)
  print('AUDIT_RESULT',json.dumps(receipt),flush=True)
  if exitcode or (kind=='axioms' and not receipt['axioms_approved']):
   print('AUDIT_FAILURE_STDERR',err.decode(),flush=True);sys.exit(1)
(root/'receipts'/'all32-audit-results.json').write_text(json.dumps(allreceipts,indent=2)+'\n')
print('ALL32_AUDIT_COMPLETE',flush=True)
