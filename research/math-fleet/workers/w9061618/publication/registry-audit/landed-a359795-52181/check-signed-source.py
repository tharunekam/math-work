from pathlib import Path
from hashlib import sha256, sha1
from urllib.request import Request, urlopen
from urllib.parse import urlencode
from concurrent.futures import ThreadPoolExecutor
import json,subprocess,base64,datetime
p=Path(__file__).resolve().parent
out=p/'landing-a359795'
out.mkdir(exist_ok=True)
rows=json.loads((p/'registry-2248.json').read_bytes())['rs']
row=next(r for r in rows if r['blob']=='86c4791a54e94c097cafdff4eb4e542acb29b317')
def get(url):
 with urlopen(Request(url,headers={'User-Agent':'math-work-canonical-receipt-audit','Accept':'application/json, text/plain'}),timeout=50) as r:
  assert r.status==200
  return r.read()
ledger=json.loads(get('https://lefttosolve.com/api/receipts?after=52180&limit=3'))
item=next(x for x in ledger['receipts'] if x['seq']==52181)
ver,seq,when,owner,path,blob,sha,envelope,sigDigest,prev=item['line'].split()
assert (ver,seq,owner,path,blob,sha)==('r1','52181','tharunekam',row['path'],row['blob'],'e7f7d718cf93c71bf2e2cdd15da69a3edceee7bc7a6f0d2b3a0dfcee509d39f8')
assert sha256(item['line'].encode()).hexdigest()==item['entryHash']=='9f45a3a50ec4b183ed69b582547ceebb0fdc562cfea300cbdca0d8ae25c69f7b'
b=json.loads(get('https://lefttosolve.com/api/submissions/'+envelope))
assert b['id']==envelope and b['handle']==owner and 'file %s %s %s'%(path,blob,sha) in b['manifest'].splitlines()
(out/'signed-envelope.json').write_text(json.dumps(b,indent=2)+'\n')
(out/'ledger.json').write_text(json.dumps(ledger,indent=2)+'\n')
rawsig=b['signature'].encode()
assert sha256(base64.b64decode(b''.join(rawsig.strip().splitlines()[1:-1]),validate=True)).hexdigest()==sigDigest
sig=out/'signature';sig.write_bytes(rawsig)
keys=get('https://github.com/tharunekam.keys').decode().splitlines()
allowed=out/'public-signers';allowed.write_text(''.join(owner+' '+k+'\n' for k in keys if k))
v=subprocess.run(['ssh-keygen','-Y','verify','-f',str(allowed),'-I',owner,'-n','lefttosolve-submit','-s',str(sig)],input=b['manifest'].encode(),capture_output=True)
assert v.returncode==0, v
source=(p/'work/verification/oma-publication'/path).read_bytes()
assert sha256(source).hexdigest()==sha and sha1(b'blob '+str(len(source)).encode()+b'\0'+source).hexdigest()==blob
children=[r['path'] for r in rows if r.get('prereq_blob')==blob]
def view(args):
 endpoint,by=args
 qs={'view':'earliest','paths':','.join(children)}
 if by:qs['by']=by
 u='https://lefttosolve.com/api/'+endpoint+'?'+urlencode(qs)
 return {'url':u,'response':json.loads(get(u))}
with ThreadPoolExecutor(max_workers=3) as ex:views=list(ex.map(view,[('queue',None),('pending','tharunekam'),('pending','longvvy')])) if children else []
result=dict(signed=item,bytes=len(source),envelope=envelope,envelope_state=b.get('state'),file_disposition=next(x for x in b['receipts'] if x['seq']==52181),verified_signature=v.stdout.decode()+v.stderr.decode(),envelope_url='https://lefttosolve.com/api/submissions/'+envelope,children=children,priority=views,at=datetime.datetime.now(datetime.timezone.utc).isoformat())
(out/'receipt.json').write_text(json.dumps(result,indent=2)+'\n')
print(envelope,b.get('state'),len(source),children,[(v['response'].get('earliest')) for v in views],flush=True)
