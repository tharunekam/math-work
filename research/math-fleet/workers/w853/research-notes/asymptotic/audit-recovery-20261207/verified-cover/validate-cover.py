"""Check the exact coverage, dual indexing and accepted rational endpoint of each rectangle."""
import argparse
from fractions import Fraction as Q
from pathlib import Path
import json,hashlib
p=argparse.ArgumentParser();p.add_argument('input',type=Path);p.add_argument('order',type=int);p.add_argument('--partial',action='store_true')
a=p.parse_args();n=a.order
meta={61:(63,1192850,2200,5400),64:(64,1192755,92,196),65:(66,1192728,2300,5400),67:(69,1192675,2049,5400)}
u,goal,begin,end=meta[n];current=None;covered=[];points=[];bounds=[];shelf_count=0
rows=[json.loads(line) for line in a.input.read_text().splitlines()]
def close(domain):
    active=current['rows'];br=active[0]['breaks'];vmax=Q(max(r['maxVariance'] for r in active),10000)
    lo,hi=domain
    if n==64:
        assert all(r['qlo']==(100000*lo)//4096 and r['qhi']==-((-100000*hi)//4096) for r in active)
        probes=range(lo,hi+1,2)
    else:
        assert all(r['qlo']==lo and r['qhi']==hi for r in active)
        endpoints=sorted({lo,hi,*[x for b in points for x in b['energy']]})
        probes=[*endpoints,*[Q(x+y,2) for x,y in zip(endpoints,endpoints[1:])]]
    for v in points:
        x,y=v['varianceHundredths'];i,j=br.index(x),br.index(y)
        assert 0<=i<j and v['priceMillionths']==min(min(r['raw'][i+1:j+1]) for r in active)
        assert lo<=v['energy'][0]<=v['energy'][1]<=hi
        if n==64: assert all(k%2==0 for k in v['energy'])
        lower=Q(int(v['lowerNumerator']),int(v['lowerDenominator']))
        assert lower>=Q(goal,10**6)
        bounds.append(lower)
    for h in probes:
        intervals=sorted(v['varianceHundredths'] for v in points if v['energy'][0]<=h<=v['energy'][1])
        pos=0
        for l,r in intervals:
            assert l<=pos,(h,l,pos)
            pos=max(pos,r)
        assert pos>=vmax,(h,pos,vmax)
    covered.append((lo,hi));return len(points)
for v in rows:
    if 'prices' in v:
        assert current is None
        prices=[v['prices']] if isinstance(v['prices'],dict) else v['prices']
        assert [r['n'] for r in prices]==list(range(n,u+1))
        assert all(r['unit']==10**6 and r['breaks'][0]==0 and r['breaks']==prices[0]['breaks'] and r['breaks'][-1]*10000>=r['maxVariance'] and len(r['raw'])==len(r['breaks']) for r in prices)
        current={'rows':prices};points=[]
    elif 'completedShelf' in v:
        assert current
        shelf_count+=close(v['energy']);current=None;points=[]
    else:
        assert current and v['degree'] in {10,12,13,14}
        points.append(v)
if not a.partial:assert current is None and covered and covered[0][0]==begin and covered[-1][1]==end
for (l,r),(x,y) in zip(covered,covered[1:]):assert x==r+(2 if n==64 else 0)
report={'orders':[n,u],'shelves':covered,'rectangles':shelf_count,'minLowerFraction':str(min(bounds)) if bounds else None,'target':str(Q(goal,10**6)),'complete':bool(covered and current is None and covered[0][0]==begin and covered[-1][-1]==end),'sha256':hashlib.sha256(a.input.read_bytes()).hexdigest()}
print(json.dumps(report,separators=(',',':')))
