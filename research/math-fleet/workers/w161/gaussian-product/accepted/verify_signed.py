"""Verify the original site manifest against the contributor's published GitHub keys."""
import base64,hashlib,json,subprocess,tempfile
from pathlib import Path
p=Path(__file__).resolve().parent
s=json.loads((p/'signed-submission.json').read_bytes());rec=json.loads((p/'signed-receipt-42253.json').read_bytes())['receipts'][0]
assert rec['line'].split()[1]=='42253' and rec['line'].split()[7]==s['id']
body=s['manifest'].encode();sig=s['signature'].encode()
raw=base64.b64decode(b''.join(sig.strip().splitlines()[1:-1]))
assert raw[:6]==b'SSHSIG' and int.from_bytes(raw[6:10],'big')==1
def field(b):
    n=int.from_bytes(b[:4],'big');return b[4:4+n],b[4+n:]
key,rest=field(raw[10:]);ns,rest=field(rest);assert ns==b'lefttosolve-submit'
public=subprocess.check_output(['curl','-fsSL','--max-time','20','https://github.com/'+s['handle']+'.keys'])
keys=[v for v in public.splitlines() if len(v.split())>=2 and base64.b64decode(v.split()[1])==key]
assert keys and ('file '+' '.join(rec['line'].split()[4:7])+'\n').encode() in body
with tempfile.TemporaryDirectory(dir=p) as dirname:
    d=Path(dirname);(d/'signature').write_bytes(sig);(d/'allowed').write_bytes(s['handle'].encode()+b' '+keys[0]+b'\n')
    r=subprocess.run(['ssh-keygen','-Y','verify','-f',str(d/'allowed'),'-I',s['handle'],'-n',ns.decode(),'-s',str(d/'signature')],input=body,capture_output=True)
    assert r.returncode==0,(r.stdout,r.stderr)
    evidence=dict(batch=s['id'],seq=42253,state=next(z['state'] for z in s['receipts'] if z['seq']==42253),received_at=s['received_at'],namespace=ns.decode(),public_keys_url='https://github.com/'+s['handle']+'.keys',signature_verdict=r.stdout.decode().strip(),manifest_sha256=hashlib.sha256(body).hexdigest(),proof_path=rec['line'].split()[4],git_blob=rec['line'].split()[5],proof_sha256=rec['line'].split()[6])
proof=p.parent/evidence['proof_path']
if not proof.is_file():proof=p.parent/'check'/evidence['proof_path']
assert evidence['proof_sha256']==hashlib.sha256(proof.read_bytes()).hexdigest()
assert hashlib.sha256(rec['line'].encode()).hexdigest()==rec['entryHash']
assert evidence['git_blob']==json.loads((p/'provenance.json').read_bytes())['source_git_blob']
(p/'signed-verification.json').write_text(json.dumps(evidence,indent=2)+'\n')
print(evidence)
