import json,subprocess,hashlib,concurrent.futures,tempfile
from pathlib import Path
out=Path('verified-signatures');out.mkdir(exist_ok=True)
ready={r['path']:r for r in json.load(open('archive/verification/oma-publication/ready.json'))['files']}
prior=json.load(open('archive-priority/summary.json'))
own={path:v for path,v in prior.items() if v and v.get('handle')=='tharunekam'}
def get(t):
 key,url=t;p=out/(key+'.json')
 if not p.exists():
  r=subprocess.run(['curl','-fsSL','--retry','2','--max-time','22',url,'-o',str(p)+'.tmp'],capture_output=True)
  if r.returncode:return key,None
  Path(str(p)+'.tmp').rename(p)
 try:return key,json.loads(p.read_bytes())
 except ValueError:return key,None
def batch(args):
 with concurrent.futures.ThreadPoolExecutor(3) as ex:return dict(ex.map(get,args))
seqs=sorted({x['seq'] for x in own.values()})
receipts=batch([(str(n),'https://lefttosolve.com/r/'+str(n)) for n in sorted(set(seqs)|{n-1 for n in seqs})])
bids=sorted({receipts[str(n)]['submission'].split('/')[-1] for n in seqs if receipts.get(str(n))})
envelopes=batch([(bid,'https://lefttosolve.com/api/submissions/'+bid) for bid in bids])
sigs={}
for bid,d in envelopes.items():
 if not d:continue
 with tempfile.NamedTemporaryFile() as fp:
  fp.write(d['signature'].encode());fp.flush()
  r=subprocess.run(['ssh-keygen','-Y','check-novalidate','-n','lefttosolve-submit','-s',fp.name],input=d['manifest'],capture_output=True,text=True)
  if r.returncode==0:sigs[bid]=r.stdout.strip()
result=[]
for path,v in own.items():
 n=v['seq'];r=receipts.get(str(n));prev=receipts.get(str(n-1))
 x=dict(path=path,seq=n,verified=False)
 if r and prev:
  b=r['submission'].split('/')[-1];d=envelopes.get(b)
  if b in sigs:
   rr=next((e for e in d.get('receipts',[]) if e['seq']==n),{})
   ok=(rr.get('path')==path and rr.get('handle')=='tharunekam' and rr.get('entryHash')==r['entryHash']==hashlib.sha256(r['line'].encode()).hexdigest() and rr.get('prevHash')==prev.get('entryHash') and r['line'].split()[-1]==rr['prevHash'] and f"file {path} {rr['gitBlob']} {rr['sha256']}\n" in d['manifest'])
   x.update(batch=b,state=rr.get('state'),verified=ok,entry_hash=r['entryHash'],git_blob=rr.get('gitBlob'),sha256=rr.get('sha256'),archive_matches=rr.get('gitBlob')==ready[path]['blob'] and rr.get('sha256')==ready[path]['sha256'])
 result.append(x)
Path('archive-signature-audit.json').write_text(json.dumps(dict(registered_paths=len(ready),owner_earliest_count=len(own),verified_manifests=sigs,entries=result),indent=2)+'\n')
from collections import Counter
print('states',Counter((x['verified'],x.get('archive_matches'),x.get('state')) for x in result), 'distinct envelopes',len(sigs),flush=True)
