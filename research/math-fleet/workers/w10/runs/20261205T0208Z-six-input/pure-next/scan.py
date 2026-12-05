"""Search the next disjoint pure Sadowski shell at every positive Pell parameter."""
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
from math import isqrt
import argparse,hashlib,gzip,json,sys
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'pure-lattice'))
from shell import at,translate,primitive,cutoff,pell,horner,known

def solve(index):
    m,n=index
    p=at(m,n);charts=[]
    for j in range(4):
        f=translate(p,j);num,den=primitive(f)
        bound=cutoff(f);poles=[];values=[];checks=0
        for t,s in pell(bound) if bound is not None else []:
            checks+=1
            d=horner(den,t)
            if not d: poles.append(t);continue
            x,r=divmod(horner(num,t),d)
            if r:continue
            F=(1+x)*(1+(12*t+7)*x)*(1+(12*t*t+19*t+8)*x)
            if x>0:
                y=isqrt(F);assert y*y==F
                values.append([t,s,x,y,x not in known(t,s)])
            else:values.append([t,s,x,None,False])
        raw=json.dumps([num,den],separators=(',',':')).encode()
        charts.append(dict(j=j,deg_num=len(num)-1,deg_den=len(den)-1,signature=hashlib.sha256(raw).hexdigest(),
                           bound=bound,poles=poles,integral=values,specializations=checks,
                           polynomial=[num,den] if bound is None else None))
    return dict(m=m,n=n,charts=charts)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('lo',type=int);p.add_argument('hi',type=int);args=p.parse_args()
    path=here/f'shell-{args.lo}-{args.hi}.jsonl'
    previous={(r['m'],r['n']) for r in map(json.loads,path.read_text().splitlines())} if path.exists() else set()
    labels=[(m,n) for m in range(args.hi+1) for n in range(-args.hi,args.hi+1) if args.lo<=m+abs(n)<=args.hi and not(m==0 and n<0)]
    with ProcessPoolExecutor(max_workers=3) as ex,path.open('a',buffering=1) as fp:
        for r in ex.map(solve,(z for z in labels if z not in previous),chunksize=1):
            fp.write(json.dumps(r,separators=(',',':'))+'\n')
            for c in r['charts']:
                for v in c['integral']:
                    if v[-1]: print('SIX',r['m'],r['n'],c['j'],v,flush=True)
    rs=list(map(json.loads,path.read_text().splitlines()))
    assert len(rs)==len(set(labels)) and {(r['m'],r['n']) for r in rs}==set(labels)
    charts=[c for r in rs for c in r['charts']]
    gz=gzip.compress(path.read_bytes(),mtime=0);path.with_suffix('.jsonl.gz').write_bytes(gz)
    output=dict(shell=[args.lo,args.hi],vectors=len(rs),charts=len(charts),distinct=len({r['signature'] for r in charts}),
                direct_pell_chart_parameter_tests=sum(r['specializations'] for r in charts),
                poles=[r for r in rs if any(c['poles'] for c in r['charts'])],
                integral=[r for r in rs if any(c['integral'] for c in r['charts'])],
                polynomial=[r for r in rs if any(c['bound'] is None for c in r['charts'])],
                jsonl_sha256=hashlib.sha256(path.read_bytes()).hexdigest(),gzip_sha256=hashlib.sha256(gz).hexdigest())
    path.with_suffix('.summary.json').write_text(json.dumps(output,indent=2)+'\n')
    print({k:v for k,v in output.items() if k not in ('poles','integral','polynomial')})
