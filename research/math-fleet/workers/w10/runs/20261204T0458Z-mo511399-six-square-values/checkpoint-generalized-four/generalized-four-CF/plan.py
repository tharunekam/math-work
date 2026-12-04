"""Deduplicate known four-input coefficients against completed finite scans and project all eligible curves."""
from pathlib import Path
import json,gzip,sys
from math import gcd,prod
here=Path(__file__).resolve().parent;el=here.parent/'elliptic-search';ps=here.parent/'pell-specializations'
sys.path.insert(0,str(ps))
from projected import prepare_curve
from fast_residue import local_roots,local,mods,isqrt
def plan():
    old={};allrows=[]
    def exclude(abc,why):old.setdefault(tuple(abc),set()).add(why)
    for name in ('published-five-inputs.tsv','inverse105-input.tsv'):
        for line in (el/name).read_text().splitlines():exclude(list(map(int,line.split()[:3])),name)
    for r in json.loads((ps/'first16-summary.json').read_text())['cases']:exclude(r['abc'],'first16-summary')
    for r in json.load(gzip.open(el/'767-bounded-crosscheck.json.gz'))['rows']:exclude(r['coefficients'],'767-bounded')
    paths=[el/'fresh-four-refinements-cf100.json',el/'fresh-rank4-cf80.json']
    for d in ('new-complement-cf60','new-highrank-cf80','hybrid-new-receipts'):paths.extend((el/d).glob('*.json'))
    for p in paths:
        data=json.loads(p.read_text())
        for r in (data if isinstance(data,list) else [data]):
            abc=r.get('triple',r.get('abc'))
            if abc and (r.get('bounded_x') or r.get('status')=='exhausted_to_bound' or r.get('blocked')==0):exclude(abc,p.name)
    oldpart=json.loads((el/'cf-family60-partial55.json').read_text())
    for r in oldpart:
        if r.get('blocked')==0:exclude(r['triple'],'old-complete')
    raw=(el/'family60-distinct-input.tsv').read_text().splitlines();seen=set();excluded=[];summary=[]
    for i,line in enumerate(raw,1):
        a,b,c,k,*xs=map(int,line.split());abc=(a,b,c);assert a==1 and len(xs)==k and min(xs)>0
        if abc in old or abc in seen:
            excluded.append({'index':i,'abc':abc,'why':sorted(old.get(abc,{'duplicate'}))});continue
        seen.add(abc);t=(c-1)//b-1;assert c==1+b*(t+1)
        vals={'b':b,'t1':t+1,'c_minus_b':c-b,'L':b-1}
        r=prepare_curve(b,c,xs,vals,dict(index=i,t=t,s=None,seed_xs=xs))
        if r['status']!='projected':allrows.append(r);summary.append(dict(index=i,status=r['status'],unverified=r['unverified_cofactors']));continue
        F={int(p):e for p,e in r['fully_factored']['L'].items()};cost=0
        for kk in r['squareclasses']:
            if not all(local(1%m,b%m,c%m,kk%m,m) for m in mods):continue
            D=b*kk
            if isqrt(D)**2==D:continue
            cost+=prod(sum(len(oo[2]) for oo in local_roots(D%(p**(2*e)),p,e)) for p,e in F.items())
        r['estimated_streams']=cost;allrows.append(r);summary.append(dict(index=i,abc=abc,status='projected',raw=r['raw_k_count'],projected=len(r['squareclasses']),estimated_streams=cost))
    (here/'projected.json.gz').write_bytes(gzip.compress(json.dumps(allrows,separators=(',',':')).encode(),compresslevel=9,mtime=0))
    report=dict(input=len(raw),excluded=excluded,eligible=summary)
    (here/'plan.json').write_text(json.dumps(report,indent=2)+'\n')
    print('total',len(raw),'excluded',len(excluded),'eligible',len(summary),'projected',sum(r['status']=='projected' for r in summary),'streams',sum(r.get('estimated_streams',0) for r in summary),'largest',sorted([r.get('estimated_streams',0) for r in summary],reverse=True)[:8])
if __name__=='__main__':plan()
