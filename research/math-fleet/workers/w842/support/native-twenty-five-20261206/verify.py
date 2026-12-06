import datetime,hashlib,json,subprocess,time,pathlib
root=pathlib.Path(__file__).resolve().parent
files={'paired/large-target-sieve/affine-strip/twenty-five.mjs':'8f9927c31a09b9fa0b2001623e05be341abedceb','paired/large-target-sieve/affine-strip/verified-twenty-five.json':'e4024a27ca4f09dcca93a8d47738e92999020456','paired/bounded-nine-model.mjs':'0916c78e18bf7c3e362f3f935c7f66ed54ed6626','paired/ordered-endpoints/ordered-endpoints.mjs':'31985f79b4f537000da39585abbce5b2761bdcd1','paired/large-target-sieve/affine-strip/graphs-25.json':'77e833c450c1201d9c3505354a3377115810cea7','paired/affine-grid/all-c-targets-2598.json':'c8ccfcb40bbbe702517e1c8843f649b3f300941f'}
sha={}
for p,blob in files.items():
 b=(root/p).read_bytes(); assert hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==blob; sha[p]=hashlib.sha256(b).hexdigest()
cmd=['node','paired/large-target-sieve/affine-strip/twenty-five.mjs']; start=datetime.datetime.now(datetime.timezone.utc).isoformat(); t=time.perf_counter()
with open(root/'stdout.json','wb') as out,open(root/'stderr.txt','wb') as err:
 try: rc=subprocess.run(cmd,cwd=root,stdout=out,stderr=err,timeout=240).returncode
 except subprocess.TimeoutExpired: rc=124
elapsed=time.perf_counter()-t
for p in ['stdout.json','stderr.txt','verify.py']:sha[p]=hashlib.sha256((root/p).read_bytes()).hexdigest()
match=(root/'stdout.json').read_bytes()==(root/'paired/large-target-sieve/affine-strip/verified-twenty-five.json').read_bytes()
receipt={'source_commit':'7d688ed4ee3f3f79419cf59482df95cc25cf0e03','source_blobs':files,'command':cmd,'node':subprocess.check_output(['node','--version'],text=True).strip(),'started_at':start,'elapsed_seconds':elapsed,'exit_code':rc,'stdout_matches_expected':match,'sha256':sha}
(root/'receipt.json').write_text(json.dumps(receipt,indent=2)+'\n'); print(json.dumps(receipt,indent=2)); assert rc==0 and match
