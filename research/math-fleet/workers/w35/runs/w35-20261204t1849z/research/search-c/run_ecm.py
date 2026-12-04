#!/usr/bin/env python3
"""Bounded, deterministic search-only GMP-ECM runs for assigned q9497."""
import argparse
from concurrent.futures import ThreadPoolExecutor,as_completed
from datetime import datetime,timezone
import hashlib,json,re,subprocess,threading,time
from pathlib import Path
ROOT=Path(__file__).resolve().parent
ECM=ROOT.parent/'tools/bin/ecm'
STOP=threading.Event()

def search(part,start,count,b1,b2):
    inp=ROOT/f'aur-q9497-{part}.txt';raw=inp.read_bytes();N=int(raw)
    summary=[]
    for i in range(count):
        if STOP.is_set():break
        sigma=start+i
        prefix=ROOT/f'q9497-{part}-ecm-sigma{sigma}-B{b1}-B2{b2}'
        command=[str(ECM),'-sigma',str(sigma),'-maxmem','128',str(b1),str(b2)]
        begun=time.monotonic();timed=False
        with inp.open('rb') as src,prefix.with_suffix('.stdout.log').open('wb') as out,prefix.with_suffix('.stderr.log').open('wb') as err:
            try:result=subprocess.run(command,stdin=src,stdout=out,stderr=err,timeout=120);rc=result.returncode
            except subprocess.TimeoutExpired:timed=True;rc=None
        output=prefix.with_suffix('.stdout.log').read_text()
        row={'q':9497,'cofactor':part,'method':'ECM','sigma':sigma,'command':command,'input_sha256':hashlib.sha256(raw).hexdigest(),'exit_code':rc,'timeout':timed,'elapsed_seconds':round(time.monotonic()-begun,3),'at_utc':datetime.now(timezone.utc).isoformat()}
        factors=[]
        for value in re.findall(r'Factor found in step\s+\d+\s*:\s*(\d+)',output,re.I):
            d=int(value)
            assert N%d==0 and pow(2,18994,d)==d-1,(part,d)
            entry={'r':d,'digits':len(value),'proper':1<d<N,'mod3':d%3,'mod5':d%5,'verified_divides_input':True,'verified_pow_mod_eq_neg_one':True,'direct_criterion_witness':d%3==2 and d%5!=0}
            factors.append(entry)
            if 1<d<N:
                (ROOT/f'q9497-{part}-factor-{sigma}.json').write_text(json.dumps({**row,**entry},indent=2)+'\n')
                print(json.dumps({'event':'verified_factor',**row,**entry}),flush=True)
                STOP.set()
        row['factors']=factors
        prefix.with_suffix('.json').write_text(json.dumps(row,indent=2)+'\n')
        summary.append(row)
        if i%4==3 or i==count-1 or timed or factors:
            print(json.dumps({'event':'progress','part':part,'last_sigma':sigma,'completed':len(summary),'seconds':round(sum(x['elapsed_seconds'] for x in summary),3),'factors':factors}),flush=True)
    return {'part':part,'runs':len(summary),'proper_factor_found':STOP.is_set()}

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--start',type=int,default=9497001);ap.add_argument('--count',type=int,default=32);ap.add_argument('--b1',type=int,default=50000);ap.add_argument('--b2',type=int,default=5000000);args=ap.parse_args()
    with ThreadPoolExecutor(2) as pool:
        jobs=[pool.submit(search,p,args.start+(1000 if p=='M' else 0),args.count,args.b1,args.b2) for p in ['L','M']]
        for f in as_completed(jobs):print(json.dumps({'event':'done',**f.result()}),flush=True)
