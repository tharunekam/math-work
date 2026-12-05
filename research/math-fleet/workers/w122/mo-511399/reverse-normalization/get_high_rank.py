"""Collect full-two-torsion high-rank witness coordinates from ICARM and complete the square."""
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as F
from math import prod
from pathlib import Path
import hashlib,json,re,sys,time,urllib.request
from sympy import Poly,Symbol

BASE='https://elliptic-rank.icarm.cloud'
X=Symbol('x')

def read(url):
    for i in range(4):
        try:
            req=urllib.request.Request(url,headers={'User-Agent':'mathematical-witness-replay'})
            with urllib.request.urlopen(req,timeout=20) as response:return response.read()
        except OSError:
            if i==3:raise
            time.sleep(1+i)

def fetch(i):
    url=BASE+'/curve/'+str(i)+'.json';raw=read(url);data=json.loads(raw)
    a1,a2,a3,a4,a6=map(int,data['ainvs']);assert data['torsion']==[2,2] and data['rank_lower_bound']>=12
    A=F(a2)+F(a1*a1,4);B=F(a4)+F(a1*a3,2);C=F(a6)+F(a3*a3,4)
    roots=sorted(F(int(r.p),int(r.q)) for r in Poly(X**3+A*X**2+B*X+C,X).ground_roots());assert len(roots)==3
    points=[]
    for xs,ys in data['points']:
        x,y=F(xs),F(ys);v=y+(a1*x+a3)/2
        assert v*v==prod(x-r for r in roots)
        if v:points.append([str(x),str(v)])
    return {'id':'icarm-'+str(i),'url':url,'source_sha256':hashlib.sha256(raw).hexdigest(),'rank_lower_bound':data['rank_lower_bound'],'roots':list(map(str,roots)),'points':points}

if __name__=='__main__':
    page=read(BASE+'/curves?minrank=12&torsion=2x2');ids=sorted({int(i) for i in re.findall(rb'/curve/(\d+)"',page)});assert len(ids)>=90
    with ThreadPoolExecutor(max_workers=4) as pool:rows=list(pool.map(fetch,ids))
    Path(sys.argv[1]).write_text(json.dumps(rows,separators=(',',':'))+'\n');print('models',len(rows),'with generators',sum(bool(m['points']) for m in rows),'points',sum(len(m['points']) for m in rows),flush=True)
