"""Sum disjoint rational upward crossings in checked width/height rectangles."""
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from math import gcd
from pathlib import Path
import argparse
import json
import subprocess

HERE=Path(__file__).resolve().parent

def run(exe,lo,hi,wl,wh,output,jobs=2,verify=False):
    prices=[(a,d) for d in range(2,wh+2) for a in range(1,min(d,hi+1))
            if gcd(a,d)==1 and a*wh>=d*lo and (d-a)*(wh-1)>=d*(lo-1)]
    rows=defaultdict(int);pop=0;events=0
    digest=sha256()
    def worker(price):
        a,d=price
        response=subprocess.run([exe,str(a),str(d),str(lo),str(hi),str(wl),str(wh),
                                 str(int(verify))],capture_output=True,check=True)
        return response.stdout
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        for raw in pool.map(worker,prices):
            digest.update(raw)
            if raw:pop+=1
            for line in raw.splitlines():
                a,d,m,w,c=map(int,line.split())
                assert c>0 and lo<=m<=hi and wl<=w<=wh and gcd(a,d)==1
                rows[m,w]+=c
                events+=1
    report=dict(scope='exact unrestricted integer signed difference counts by disjoint upward crossing',
                source_sha256=sha256((HERE/'exact_crossing.cpp').read_bytes()).hexdigest(),
                driver_sha256=sha256(Path(__file__).read_bytes()).hexdigest(),
                budget_range=[lo,hi],width_range=[wl,wh],prices_evaluated=len(prices),
                prices_with_events=pop,nonempty_price_budget_width_cells=events,events_sha256=digest.hexdigest(),
                rows=[dict(budget=m,width=w,bad=str(rows[m,w]))
                      for m in range(lo,hi+1) for w in range(wl,wh+1)])
    for m in range(lo,hi+1):
        for w in range(wl,wh+1):
            assert 0<=rows[m,w]<=1<<w
            if w>wl:assert rows[m,w]>=rows[m,w-1]
            if m>lo:assert rows[m,w]<=rows[m-1,w]
    output.write_text(json.dumps(report,indent=1)+'\n')
    print('prices',len(prices),'exact width-budget counts',len(report['rows']),flush=True)

if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('executable',type=Path);ap.add_argument('budget_lo',type=int);ap.add_argument('budget_hi',type=int)
    ap.add_argument('width_lo',type=int);ap.add_argument('width_hi',type=int);ap.add_argument('output',type=Path)
    ap.add_argument('--jobs',type=int,default=2);ap.add_argument('--verify-mass',action='store_true')
    args=ap.parse_args()
    run(args.executable,args.budget_lo,args.budget_hi,args.width_lo,args.width_hi,
        args.output,args.jobs,args.verify_mass)
