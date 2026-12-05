"""Preserve and check the site receipt for the accepted Gaussian-fiber proof."""
import base64, hashlib, json, pathlib,subprocess,tempfile,urllib.request
here=pathlib.Path(__file__).resolve().parent
def read(url):
 with urllib.request.urlopen(urllib.request.Request(url,headers={'User-Agent':'Mozilla/5.0'}),timeout=22) as r:return r.read()
def save(url,name):
 b=read(url);(here/name).write_bytes(b);return json.loads(b)
receipt_url='https://www.lefttosolve.com/api/receipts?after=42253&limit=1'
rec=save(receipt_url,'receipt-42254.json')['receipts'][0]
version,seq,date,who,path,blob,sha,batch,manifest_hash,previous=rec['line'].split()
assert (version,seq,date,who)==('r1','42254','2026-12-05T13:31:57.435Z','tharunekam')
proof=(here.parent/'Proof.lean').read_bytes();assert hashlib.sha256(proof).hexdigest()==sha
assert blob==hashlib.sha1(b'blob '+str(len(proof)).encode()+b'\0'+proof).hexdigest()
assert path==json.loads((here.parent/'run-47514048126'/'verdict.json').read_bytes())['file']
sub_url='https://www.lefttosolve.com/api/submissions/'+batch
s=save(sub_url,'submission.json');assert s['id']==batch and s['handle']==who
body=s['manifest'].encode();signature=s['signature'].encode()
assert ('file '+' '.join((path,blob,sha))+'\n').encode() in body
raw=base64.b64decode(b''.join(signature.strip().splitlines()[1:-1]));assert raw[:10]==b'SSHSIG\x00\x00\x00\x01'
def field(b):
 n=int.from_bytes(b[:4],'big');return b[4:4+n],b[4+n:]
pub,rem=field(raw[10:]);ns,_=field(rem);assert ns==b'lefttosolve-submit'
keys=read('https://github.com/'+who+'.keys');key=next(x for x in keys.splitlines()if len(x.split())>=2 and base64.b64decode(x.split()[1])==pub)
with tempfile.TemporaryDirectory(dir=here)as d:
 d=pathlib.Path(d);(d/'allowed').write_bytes(who.encode()+b' '+key+b'\n');(d/'sig').write_bytes(signature)
 tag=subprocess.check_output(['ssh-keygen','-Y','verify','-f',str(d/'allowed'),'-I',who,'-n',ns.decode(),'-s',str(d/'sig')],input=body).decode().strip()
state=next(x['state']for x in s['receipts']if x['seq']==42254)
summ={'status':'SUBMITTED','site_state':state,'signed_at':date,'handle':who,'seq':int(seq),'target':path,'official_checker_run':47514048126,'checker_source_commit':'6ee54b316a39cd5983269931b3637a047838b692','proof_git_blob':blob,'proof_sha256':sha,'receipt_url':receipt_url,'submission_url':sub_url,'batch':batch,'manifest_sha256':hashlib.sha256(body).hexdigest(),'signature_check':tag}
(here/'verification.json').write_text(json.dumps(summ,indent=2)+'\n');print(json.dumps(summ))
