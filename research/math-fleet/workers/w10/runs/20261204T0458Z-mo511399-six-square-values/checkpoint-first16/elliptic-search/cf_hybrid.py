"""Exact complete bounded scans for selected new curves, switching between the two proven enumerators."""
from cf_partial import mods,local,factors
from cf_pell import bounded
from cf_residue import residue_bounded
from math import isqrt,gcd
from pathlib import Path
import json,sys,time

def scan(a,b,c,xs,exp):
    ps=sorted(set(factors(c-a))|set(factors(c-b)));ks=[1]
    for p in ps:
        if c%p:ks += [k*p for k in ks]
    N=(b-a)**2;high=10**exp;Umax=2*a*b*high+a+b
    result={'triple':[a,b,c],'bounded_x':str(high),'seed':xs,'num_k':len(ks),'local_excluded':0,'classes':[],'all_positive':[]}
    allpoints=set()
    for k in sorted(ks):
        if not all(local(a%m,b%m,c%m,k%m,m) for m in mods):
            result['local_excluded']+=1;continue
        D=a*b*k;h=isqrt(D);cost=1+N//(2*h);easy=cost<=170 or h*h==D
        op=bounded if easy else residue_bounded
        pts=op(D,N,Umax);verified=set()
        for U,V in pts:
            if U<=a+b or (U-a-b)%(2*a*b) or V%2:continue
            x=(U-a-b)//(2*a*b);v=c*x+1
            if v%k or isqrt(v//k)**2!=v//k:continue
            z=(a*x+1)*(b*x+1)*v;assert isqrt(z)**2==z;verified.add(x)
        allpoints.update(verified);result['classes'].append([k,'bounded' if easy else 'residue',len(pts),sorted(verified)])
    result['all_positive']=sorted(allpoints)
    assert {x for x in xs if x<=high}<=allpoints
    return result

if __name__=='__main__':
    source,out,exp=sys.argv[1:4];dest=Path(out);dest.mkdir(exist_ok=True)
    for l in Path(source).read_text().splitlines():
        a,b,c,k,*xs=map(int,l.split());assert len(xs)==k
        fn=dest/f'{a}_{b}_{c}.json'
        if fn.exists():continue
        r=scan(a,b,c,xs,int(exp));fn.write_text(json.dumps(r,separators=(',',':'))+'\n')
        print(a,b,c,r['all_positive'],flush=True)
