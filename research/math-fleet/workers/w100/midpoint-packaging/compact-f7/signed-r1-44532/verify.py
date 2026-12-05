"""Verify the published R1 manifest, receipt and exact local Lean source."""
from pathlib import Path
import base64, hashlib, json, subprocess, tempfile, urllib.request

folder = Path(__file__).resolve().parent
packet = json.loads((folder / 'submission.json').read_bytes())
receipt = json.loads((folder / 'receipt.json').read_bytes())
entry, = (row for row in packet['receipts'] if row['seq'] == 44532)
source = (folder.parent / 'arxiv-2609.07551.R1.lean').read_bytes()
assert receipt['seq'] == entry['seq'] and packet['handle'] == entry['handle'] == 'tharunekam'
assert packet['id'] == entry['submission'] == '719d13cd1d0c0900c95e3528'
assert entry['path'] == 'reductions/arxiv-2609.07551.R1.lean'
assert entry['sha256'] == hashlib.sha256(source).hexdigest()
assert entry['gitBlob'] == hashlib.sha1(b'blob '+str(len(source)).encode()+b'\0'+source).hexdigest()
assert receipt['entryHash'] == hashlib.sha256(receipt['line'].encode()).hexdigest() == entry['entryHash']
manifest = packet['manifest'].encode()
assert f"file {entry['path']} {entry['gitBlob']} {entry['sha256']}\n".encode() in manifest
signature = packet['signature'].encode()
raw = base64.b64decode(b''.join(signature.strip().splitlines()[1:-1]))
assert raw[:10] == b'SSHSIG\x00\x00\x00\x01'
def unpack(s):
    n = int.from_bytes(s[:4], 'big')
    return s[4:4+n], s[4+n:]
public, rest = unpack(raw[10:]); namespace, rest = unpack(rest)
assert namespace == b'lefttosolve-submit'
url = 'https://github.com/tharunekam.keys'
request = urllib.request.Request(url,headers={'User-Agent':'Mozilla/5.0'})
with urllib.request.urlopen(request,timeout=18) as response:
    keys=response.read().splitlines()
key, = (s for s in keys if len(s.split())>=2 and base64.b64decode(s.split()[1]) == public)
with tempfile.TemporaryDirectory(dir=folder) as tmp:
    path=Path(tmp)
    (path/'allowed').write_bytes(b'tharunekam '+key+b'\n')
    (path/'signature').write_bytes(signature)
    verdict=subprocess.run(['ssh-keygen','-Y','verify','-f',str(path/'allowed'),'-I','tharunekam',
                            '-n',namespace.decode(),'-s',str(path/'signature')],input=manifest,check=True,capture_output=True)
data=dict(seq=entry['seq'],batch=packet['id'],handle=packet['handle'],path=entry['path'],sha256=entry['sha256'],
          git_blob=entry['gitBlob'],bytes=len(source),received_at=entry['receivedAt'],state=entry['state'],
          entry_hash=entry['entryHash'],manifest_sha256=hashlib.sha256(manifest).hexdigest(),
          keys_source=url,signature_verdict=verdict.stdout.decode().strip(),canonical_receipt='https://www.lefttosolve.com/r/44532')
(folder/'verification.json').write_text(json.dumps(data,indent=2)+'\n')
print(data)
