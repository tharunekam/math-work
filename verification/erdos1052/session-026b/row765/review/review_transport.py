from pathlib import Path
import ast,datetime,hashlib,json,re
ROOT=Path('/workspace/scratch/448e01ac7b0a');D=ROOT/'e1052-026b/review-765';OLD=ROOT/'e1052-026b/row764/publication/authenticate_in_memory.py';NEW=ROOT/'e1052-026b/row765/publication/authenticate_in_memory.py';R=ROOT/'e1052-026b/row765/runs/49277660567-1'
checks=[]
def need(ok,label):
 checks.append({'label':label,'passed':bool(ok)})
 if not ok:raise ValueError(label)
def ident(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
need(ident(OLD.read_bytes())['sha256']=='981b7f28dcccb95e9c64937a3d6f652420cede9de509ddf3dadeadcb59878c0e','accepted transport exact source')
need(ident(NEW.read_bytes())=={'bytes':12036,'sha256':'5fb6b06e9dba107040a280a5cb72d831bab19e3b85a1fd3ca676e631eeca1bfd','git_blob':'7a17e703dc5c47262bd13685b5442d7437d3fb78'},'candidate transport exact source')
replacements={'49270745870':'49277660567','151588099051':'151611956684','dd18efa2d746c04efdf34cf3e921fd02c356181f':'2ba1e51cc184a2efa8ecc9ab2a267b3e158d532d','1f75f9a1e01aaaa0dbe494e5a2203f8e31d7cfa4':'afc4b5c6548fec0c3ce819de850e7b0b280c6b59','8fcf1a00b283c707464dedb3d04a2bd192a1f235':'67392b6362d3415c64b023efec1199f84ac80766','16743585023':'16747961166','15568594':'15331033','55a790baa725c355e9e195a71257580072383657227ce9db77d9091db78312ce':'da5ee644f8c229085425c4a439134b2afa502cfe0292e2d26fd612e4615c177a','7745962':'7626122','d183cb2b47f4c2129d721d1ebf6ca1ac663470fe060a7ad1d7a8819dd28d0af2':'76f1d4b46550c212eafeaf9409b28cfa9db7fbb299ce4a6b78203c889597f030','9961a35cfedd64bc6d3a679da295b0ba4c55fcce6e437872938dded9fe412b00':'1c52d0611cf0d8fa39d673dc8f104bd2c4358752eec2cd72301433ea7d953787','row764':'row765'}
expected=OLD.read_text()
for a,b in replacements.items():need(a in expected,'original parameter exists '+a);expected=expected.replace(a,b)
need(expected==NEW.read_text(),'whole transport byte reconstruction changes only reviewed original-row and actual evidence parameters')
compile(NEW.read_text(),str(NEW),'exec');need(True,'candidate syntax compile without execution')
constants={n.targets[0].id:ast.literal_eval(n.value) for n in ast.parse(NEW.read_text()).body if isinstance(n,ast.Assign) and len(n.targets)==1 and isinstance(n.targets[0],ast.Name) and n.targets[0].id in ['RUN','JOB','WORKFLOW','SOURCE','EVIDENCE','ARTIFACT','ZIP_SIZE','ZIP_SHA','TAR_SIZE','TAR_SHA','READER_SHA','SERIALIZER_SHA','TAR_SUFFIX']}
run=json.loads((R/'run.json').read_text());jobs=json.loads((R/'jobs.json').read_text());artifacts=json.loads((R/'artifacts.json').read_text());job=jobs['jobs'][0];a=artifacts['artifacts'][0]
need(run['id']==constants['RUN'] and run['head_sha']==constants['WORKFLOW'] and run['status']=='completed' and run['conclusion']=='success','actual terminal run identity/success')
need(run['path']=='.github/workflows/e1052-row765-026b.yml' and run['run_attempt']==1,'actual workflow/attempt')
need(jobs['total_count']==1 and job['id']==constants['JOB'] and job['run_id']==constants['RUN'] and job['head_sha']==constants['WORKFLOW'] and job['conclusion']=='success','actual terminal job identity/success')
need(artifacts['total_count']==1 and a['id']==constants['ARTIFACT'] and a['size_in_bytes']==constants['ZIP_SIZE'] and a['digest']=='sha256:'+constants['ZIP_SHA'],'actual outer artifact API size/hash')
need(a['name']=='e1052-row765-026b-49277660567-1','exact expected artifact name')
records=[]
for line in (R/'job.log').read_text().splitlines():
 if 'ROW765_PUBLICATION ' in line:
  try:records.append(json.loads(line.split('ROW765_PUBLICATION ',1)[1]))
  except json.JSONDecodeError:pass
need(records==json.loads((R/'publication-log-records.json').read_text()),'retained publication records match actual raw job log')
candidates=[x for x in records if x['mode']=='candidate'];evidences=[x for x in records if x['mode']=='evidence']
need(len(candidates)==len(evidences)==1,'one actual candidate and one evidence publication')
need(candidates[0]['commit']==constants['SOURCE'] and evidences[0]['commit']==constants['EVIDENCE'],'actual immutable source/evidence commits')
e=evidences[0]['record'];need(e['archive']=={'path':'row765-complete.tar.gz','bytes':constants['TAR_SIZE'],'sha256':constants['TAR_SHA']},'original native tar expected size/hash from genuine publication log')
need(e['workflow_source_commit']==constants['WORKFLOW'] and e['run_id']==constants['RUN'] and e['attempt']==1,'publication run binding')
need(constants['TAR_SUFFIX']=='verification/erdos1052/session-026b/row765/runs/49277660567-1/row765-complete.tar.gz','exact owned tar suffix')
reader=ROOT/'e1052-026b/row765/authentication/authenticate.py';ser=reader.with_name('lean-module.cpp');need(ident(reader.read_bytes())['sha256']==constants['READER_SHA'],'frozen independently reviewed reader')
need(ident(ser.read_bytes())['sha256']==constants['SERIALIZER_SHA'],'unchanged official serializer snapshot')
for guard in ['F_ADD_SEALS','F_GET_SEALS','REQUIRED_SEALS = 0x0001 | 0x0002 | 0x0004 | 0x0008','pass_fds','--require-pass','all_outer_member_crc_and_hashes_checked']:
 need(guard in NEW.read_text(),'preserved transport guard '+guard)
report={'schema':'e1052-row765-independent-transport-review-v1','session_id':'sess-20261214-0607-026b','status':'PARAMETER_ONLY_TRANSPORT_REVIEW_PASS_ACTUAL_AUTHENTICATION_PENDING','utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'checks_passed':len(checks),'checks':checks,'blocking_findings':[],'wrapper':{'path':str(NEW),**ident(NEW.read_bytes())},'accepted_baseline':ident(OLD.read_bytes()),'actual_pins':constants,'input_bindings':{p.name:ident(p.read_bytes()) for p in [R/'run.json',R/'jobs.json',R/'artifacts.json',R/'job.log',R/'publication-log-records.json']},'review_source':ident(Path(__file__).read_bytes()),'preserved_review_instrumentation_refusal':'transport-review-attempt1.json','download_executed':False,'reader_executed':False,'lean_executed':False,'remote_mutations':False,'limitations':['Only the transport parameter substitution and its actual metadata/raw-log inputs were independently reviewed.','Whole original ZIP/tar CRC/hash and native reader acceptance must still come from the single actual reviewed transport execution.','No native acceptance or owned claim completion follows merely from this transport approval.']}
out=D/'transport-peer-review.json';out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps({'path':str(out),**ident(out.read_bytes()),'checks_passed':len(checks)},indent=2))
