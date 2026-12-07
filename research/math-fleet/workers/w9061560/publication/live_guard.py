"""Read public signed and pending paths, canonical prerequisites, and the live Green card."""
import argparse,datetime,json,re,subprocess
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
from urllib.parse import urlencode
from urllib.request import Request,urlopen
HERE=Path(__file__).resolve().parent;W=HERE.parent
q=json.loads((W/'partition/verification.json').read_text())
target=q['problem']; parts=target.split('.')
protected=['proofs/'+'.'.join(parts[:n+1])+'.lean' for n in range(1,len(parts)) if n==1 or re.fullmatch('H[0-9]+',parts[n])]
protected+=list(q['files'])
signed_control='proofs/mo-361229.R1.H1.lean';pending_control='proofs/Erdos30.erdos_30.variants.obryant.lean'
guarded=sorted(set(protected))
def read(ep):
 req=Request('https://www.lefttosolve.com/api/'+ep,headers={'User-Agent':'Mozilla/5.0','Accept':'application/json'})
 with urlopen(req,timeout=25) as resp:return json.load(resp)
def data_for(view,positive):
 return urlencode({'view':'earliest','paths':','.join(guarded+[positive]),**({'by':'tharunekam'} if view=='pending' else {})})
def check():
 with ThreadPoolExecutor(3) as pool:
  futures=[pool.submit(read,ep) for ep in ['queue?'+data_for('signed',signed_control),'pending?'+data_for('pending',pending_control),'problems/'+target]]
  signed,pending,card=[f.result() for f in futures]
 assert signed.get('enabled') is True and signed.get('live') is True and signed['earliest'][signed_control]['seq']==38151
 assert pending['earliest'][pending_control]['pr']==155509
 assert card['id']==target
 signs={k:v for k,v in signed['earliest'].items() if k in guarded};pend={k:v for k,v in pending['earliest'].items() if k in guarded}
 return dict(checked_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),watched=guarded,positive_controls={'signed':signed['earliest'][signed_control],'pending':pending['earliest'][pending_control]},signed_hits=signs,pending_hits=pend,pending_asof=pending.get('asOf'),card={k:card.get(k) for k in ['id','kind','points','solved','refuted','blocked','liveAgents','proofFile','solution']})
if __name__=='__main__':
 parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('output',type=Path);args=parser.parse_args();out=check();args.output.write_text(json.dumps(out,sort_keys=True,indent=2)+'\n');print(out['checked_utc'],out['signed_hits'],out['pending_hits'],out['card'])
