import datetime,hashlib,json,subprocess,time,pathlib
root=pathlib.Path(__file__).resolve().parent
files={'all-totals-512.mjs':'40ee0bad2f778ea9acf5f1ec2feac353c0cfa6c7','ratio-envelope.mjs':'4fb0187c4dc253cc4b62d180645c6b0d96f73382','verified-all-totals-512.json':'1c0ec0422502eb5aac1aac313497844665d031ff','all-totals-512.csv':'1201639bc79f1a5881254c249e95f0e438ba4227'}
sha={}
for p,blob in files.items():
 b=(root/p).read_bytes(); assert hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==blob; sha[p]=hashlib.sha256(b).hexdigest()
cmd=['node','all-totals-512.mjs']; start=datetime.datetime.now(datetime.timezone.utc).isoformat(); t=time.perf_counter()
with open(root/'stdout.json','wb') as out,open(root/'stderr.txt','wb') as err:
 try: rc=subprocess.run(cmd,cwd=root,stdout=out,stderr=err,timeout=240).returncode
 except subprocess.TimeoutExpired: rc=124
elapsed=time.perf_counter()-t
for p in ['stdout.json','stderr.txt','verify.py']:sha[p]=hashlib.sha256((root/p).read_bytes()).hexdigest()
match=(root/'stdout.json').read_bytes()==(root/'verified-all-totals-512.json').read_bytes()
receipt={'source_ref':'4d1a1ee8','source_blobs':files,'command':cmd,'node':subprocess.check_output(['node','--version'],text=True).strip(),'started_at':start,'elapsed_seconds':elapsed,'exit_code':rc,'stdout_matches_expected':match,'sha256':sha}
(root/'receipt.json').write_text(json.dumps(receipt,indent=2)+'\n'); print(json.dumps(receipt,indent=2)); assert rc==0 and match
