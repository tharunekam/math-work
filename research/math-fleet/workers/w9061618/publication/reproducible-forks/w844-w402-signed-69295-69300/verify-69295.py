from pathlib import Path
from hashlib import sha256
from urllib.request import Request,urlopen
from concurrent.futures import ThreadPoolExecutor
import base64,json,subprocess,datetime
p=Path(__file__).resolve().parent
out=p/'w844-w402-signed-69295-69300'
out.mkdir(exist_ok=True)
def get(url):
    with urlopen(Request(url,headers={'User-Agent':'open-math-agents-verified-filing','Accept':'application/json, text/plain'}),timeout=50) as r:return r.read()
def document(url,file):
    raw=get(url); (out/file).write_bytes(raw);return json.loads(raw)
live=json.loads(sorted(p.glob('candidate-filings-*.json'))[-1].read_bytes())
wanted={path:r for v in live if v['group'] in ('A247824','E64') and '/queue?' in v['url'] for path,r in v['response']['earliest'].items() if 69295<=r['seq']<=69300}
registry=json.loads((p/'landing-52021/checker/verification/oma-publication/ready.json').read_bytes())
known={r['path']:dict(blob=r['blob'],sha256=r['sha256'],receipt=r['receipt']) for r in registry['files']}
for f in wanted:
    source=(p/'work/verification/oma-publication'/f).read_bytes()
    record=known[f]
    from hashlib import sha1
    assert sha256(source).hexdigest()==record['sha256']
    assert sha1(b'blob '+str(len(source)).encode()+b'\0'+source).hexdigest()==record['blob']
    verdict=json.loads((p/'work'/record['receipt']).read_bytes())
    assert verdict['ok'] and verdict['verdict']=='accepted' and not verdict['errors']
ready={'main':'b37fccd2279060e79f15df5bbeacf6d11113ba89'}
assert len(wanted)==6
intervals=[(69294,6)]
def ledger(z):
    after,limit=z;page=document('https://lefttosolve.com/api/receipts?after=%d&limit=%d'%z,'ledger-%d.json'%after);rows={}
    last=None
    for r in page['receipts']:
        version,seq,utc,handle,path,blob,sha,batch,signature,prev=r['line'].split()
        assert version=='r1' and int(seq)==r['seq'] and sha256(r['line'].encode()).hexdigest()==r['entryHash']
        if last: assert last['seq']+1==r['seq'] and prev==last['entryHash']
        last=r
        if path in wanted and wanted[path]['seq']==int(seq):
            assert (blob,sha,handle)==(known[path]['blob'],known[path]['sha256'],'tharunekam')
            rows[path]=dict(seq=int(seq),utc=utc,handle=handle,path=path,blob=blob,sha256=sha,submission=batch,sigDigest=signature,entryHash=r['entryHash'],registry_receipt=known[path]['receipt'])
    return rows
with ThreadPoolExecutor(max_workers=2) as ex: records={k:v for rs in ex.map(ledger,intervals) for k,v in rs.items()}
assert set(records)==set(wanted)
public=get('https://github.com/tharunekam.keys').decode()
(out/'owner-public.keys').write_text(public)
(out/'allowed-signers').write_text(''.join('tharunekam '+key+'\n' for key in public.splitlines() if key.strip()))
def check_batch(bid):
    b=document('https://lefttosolve.com/api/submissions/'+bid,bid+'.json')
    assert b['id']==bid and b['handle']=='tharunekam'
    manifest=b['manifest'].encode();signature=b['signature'].encode()
    sigsha=sha256(base64.b64decode(b''.join(signature.strip().splitlines()[1:-1]),validate=True)).hexdigest()
    (out/(bid+'.sshsig')).write_bytes(signature)
    verified=subprocess.run(['ssh-keygen','-Y','verify','-f',str(out/'allowed-signers'),'-I','tharunekam','-n','lefttosolve-submit','-s',str(out/(bid+'.sshsig'))],input=manifest,capture_output=True)
    assert verified.returncode==0,verified.stderr.decode()
    for r in records.values():
        if r['submission']!=bid:continue
        assert r['sigDigest']==sigsha and 'file %s %s %s'%(r['path'],r['blob'],r['sha256']) in b['manifest'].splitlines()
        env=next(x for x in b['receipts'] if x['seq']==r['seq']);assert env['entryHash']==r['entryHash'] and env['gitBlob']==r['blob'] and env['sha256']==r['sha256']
        r['envelope_row']=env
    return dict(id=bid,source='https://lefttosolve.com/api/submissions/'+bid,state=b.get('state'),public_pull=b.get('pr'),rejected=b.get('rejected'),manifest_sha256=sha256(manifest).hexdigest(),signature_digest=sigsha,exit=verified.returncode,verification=verified.stdout.decode()+verified.stderr.decode(),envelope_row_count=len(b['receipts']))
with ThreadPoolExecutor(max_workers=2) as ex: envelopes=list(ex.map(check_batch,sorted({r['submission'] for r in records.values()})))
res=dict(status='SUBMITTED',registry=ready['main'],at=datetime.datetime.now(datetime.timezone.utc).isoformat(),receipts=sorted(records.values(),key=lambda x:x['seq']),envelopes=envelopes)
(out/'evidence.json').write_text(json.dumps(res,indent=2)+'\n')
print([(b['id'],b['state'],b['exit'],b['envelope_row_count']) for b in envelopes],flush=True)
