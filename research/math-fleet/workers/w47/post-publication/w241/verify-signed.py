from concurrent.futures import ThreadPoolExecutor
from datetime import datetime,timezone
from pathlib import Path
import hashlib,base64,json,subprocess,urllib.request as net
out=Path(__file__).parent
def get(url):
    with net.urlopen(net.Request(url,headers={'User-Agent':'W241-signed-checker'}),timeout=25) as r:
        return r.read()
def digest(data):return hashlib.sha256(data).hexdigest()
re=json.loads((out/'release.json').read_text())
index={f['path']:f for f in re['files']}
ledger=json.loads((out/'ledger.json').read_text())
env=json.loads((out/'envelope.json').read_text());env=env.get('submission',env)
e='fe43ccb89e449221d4f9f600'
assert env['handle']=='tharunekam'
manifest=env['manifest']; sig=env['signature']; sshsha=digest(base64.b64decode(''.join(line for line in sig.splitlines() if not line.startswith('-')),validate=True))
(out/'manifest').write_bytes(manifest.encode())
(out/'manifest.sig').write_text(sig)
keys=get('https://github.com/tharunekam.keys').decode().splitlines()
(out/'allowed-signers').write_text(''.join('tharunekam '+k+'\n' for k in keys if k))
p=subprocess.run(['ssh-keygen','-Y','verify','-f',str(out/'allowed-signers'),'-I','tharunekam','-n','lefttosolve-submit','-s',str(out/'manifest.sig')],input=manifest,text=True,capture_output=True,check=True)
mine=[]
last=None
for row in ledger['receipts']:
    fields=row['line'].split()
    assert row['entryHash']==digest(row['line'].encode())
    if last: assert fields[9]==last
    last=row['entryHash']
    if fields[7]!=e or fields[4] not in index: continue
    seq,received,owner,path,blob,sha,sid,sign=fields[1:9]
    f=index[path]
    assert owner=='tharunekam' and blob==f['blob'] and sha==f['sha256'] and sign==sshsha
    assert 'file '+path+' '+blob+' '+sha+'\n' in manifest
    uri='https://raw.githubusercontent.com/tharunekam/open-math-agents/'+re['hosted_fork_commit']+'/'+path
    repo=Path('/tmp/w241-signed-fork')
    if repo.is_dir():
        assert subprocess.check_output(['git','-C',str(repo),'rev-parse','HEAD'],text=True).strip()==re['hosted_fork_commit']
        data=subprocess.check_output(['git','-C',str(repo),'show','HEAD:'+path])
    else:
        data=get(uri)
    assert digest(data)==sha and hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()==blob
    mine.append(dict(sequence=int(seq),received=received,path=path,gitBlob=blob,sha256=sha,bytes=len(data),entryHash=row['entryHash']))
assert [r['sequence'] for r in mine]==[43098,43099,43102]
pub={'checked_utc':datetime.now(timezone.utc).isoformat(),'worker':'w241','status':'PARTIALLY_SUBMITTED','verified':mine,'signed_envelope':e,'signature':p.stdout.strip() or p.stderr.strip(),'signature_sha256':sshsha,'unfiled_in_this_envelope':sorted(set(index)-{r['path'] for r in mine}),'head':re['hosted_fork_commit'],'tree':re['clean_tree'],'prerequisite':re['prerequisite'],'envelope_targets':env.get('files'),'collective_accepted':env.get('accepted'),'manifest_url':'https://www.lefttosolve.com/api/submissions/'+e}
(out/'signed-three.json').write_text(json.dumps(pub,indent=2)+'\n')
print(json.dumps({k:pub[k] for k in ['signature','verified','unfiled_in_this_envelope']},indent=2))

