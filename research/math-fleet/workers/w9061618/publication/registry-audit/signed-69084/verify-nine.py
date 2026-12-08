from pathlib import Path
from hashlib import sha256
from urllib.request import Request,urlopen
from concurrent.futures import ThreadPoolExecutor
import base64,json,subprocess,datetime
p=Path(__file__).resolve().parent
out=p/'nine-confirmed'
out.mkdir(exist_ok=True)
def get(url):
    with urlopen(Request(url,headers={'User-Agent':'open-math-agents-verified-filing','Accept':'application/json, text/plain'}),timeout=50) as r:return r.read()
def document(url,file):
    raw=get(url); (out/file).write_bytes(raw);return json.loads(raw)
wanted={p:o for read in json.loads((p/'fresh-priority.json').read_bytes()) if '/queue?' in read['url'] for p,o in read['response']['earliest'].items()}
ready=json.loads((p/'nine-registry.json').read_bytes())
known={i['path']:i for i in ready['rs']}
assert set(wanted)==set(known) and len(wanted)==9
intervals=[(68944,8),(69080,5)]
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
