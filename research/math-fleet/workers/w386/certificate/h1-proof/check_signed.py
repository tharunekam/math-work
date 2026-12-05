from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
from urllib.parse import urlencode
import hashlib,json,subprocess,datetime
Q=Path(__file__).resolve().parent/'conflicts'
def fetch(p,url):
 b=subprocess.check_output(['curl','--fail','-sSL','--connect-timeout','8','--max-time','35',url]);(Q/p).write_bytes(b);return b
def one(i): return json.loads(fetch(f'r{i}.json',f'https://lefttosolve.com/r/{i}'))
receipts=list(ThreadPoolExecutor(4).map(one,range(12216,12220)))
sid=receipts[0]['submission'];assert all(r['submission']==sid for r in receipts)
batch=json.loads(fetch('signed-batch.json','https://lefttosolve.com'+sid))
key=fetch('bajisci.keys','https://github.com/bajisci.keys')
(Q/'allowed_signers').write_bytes(b''.join(b'bajisci '+k+b'\n' for k in key.splitlines() if k))
(Q/'signature').write_text(batch['signature']);m=batch['manifest'].encode()
proc=subprocess.run(['ssh-keygen','-Y','verify','-f',str(Q/'allowed_signers'),'-I','bajisci','-n','lefttosolve-submit','-s',str(Q/'signature')],input=m,capture_output=True)
assert proc.returncode==0,proc.stderr
rows=[]
for r in receipts:
 b=next(z for z in batch['receipts'] if z['seq']==r['seq']); assert b['entryHash']==r['entryHash']; assert b['path'] in batch['manifest'] and b['sha256'] in batch['manifest'] and b['gitBlob'] in batch['manifest']
 rows.append({k:b[k] for k in ('seq','path','gitBlob','sha256','state','receivedAt')})
pp=json.loads((Q/'pr166922.txt').read_text())[0];blob=pp['sha'];sm=rows[-1]['gitBlob']
report=dict(time=datetime.datetime.now(datetime.timezone.utc).isoformat(),manifest_sha256=hashlib.sha256(m).hexdigest(),signer=proc.stdout.decode().strip(),rows=rows,submission=sid,pr166922_blob=blob,same_reduction=(blob==sm))
(Q/'signed-verification.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report),flush=True)
