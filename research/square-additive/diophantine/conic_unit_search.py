"""Enumerate conic parameters in the multiplicative span of the four marked rational values."""
import argparse,itertools,json,subprocess,time
from collections import Counter,defaultdict
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
from asymmetric_campaign_registry import add
from asymmetric_report import certificate
from catalog_external_seeds import sqrt_fraction
from marked_census import read_census
from transpose_search import Registry,rational_square

def charts(grids,shift_count):
    ix=0
    for g in grids:
        known=sorted(g['known']);cols=[F(a*a) for a in g['roots']]
        for i,j in itertools.combinations(range(5),2):
            c=cols[i];d=cols[j]-c;extra=[cols[z]-c for z in range(5) if z not in (i,j)]
            vs=[sqrt_fraction(t+c)+sqrt_fraction(t+cols[j]) for t in known]
            assert len(set(vs))==4 and all((v-d/v)**2/4-c==t for v,t in zip(vs,known))
            prime_list=[]
            if shift_count:
                for p in range(2,1000):
                    if any(p%q==0 for q in range(2,int(p**0.5)+1)):continue
                    if any(v.numerator%p==0 or v.denominator%p==0 for v in [d,*vs]):continue
                    prime_list.append(p)
                    if len(prime_list)==shift_count:break
                assert len(prime_list)==shift_count
            drifts=[F(1)] if not prime_list else [s for p in prime_list for s in (F(p),F(1,p))]
            for drift in drifts:
                yield ix,g['id'],c,(d,*extra,*vs,drift),cols,known
                ix+=1

def check(values,trials):
    d,*_,v,x,y,z,drift=values
    ratios=[v*v/d,x/v,y/v,z/v]
    cache=[{} for _ in ratios];seen=set()
    for cc in trials:
        q=v*drift
        for i,n in enumerate(cc):
            if n not in cache[i]:cache[i][n]=ratios[i]**n
            q*=cache[i][n]
        a=(q-d/q)**2/4
        if a not in seen:
            seen.add(a);yield a,cc

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    for n in ['census','binary','out']:ap.add_argument('--'+n,type=Path,required=True)
    ap.add_argument('--previous',nargs='+',type=Path,required=True);ap.add_argument('--bound',type=int,default=6);ap.add_argument('--depth',type=int,default=4);ap.add_argument('--primes',type=int,default=28)
    ap.add_argument('--fresh-primes',type=int,default=0);ap.add_argument('--exclude-bound',type=int,default=-1);ap.add_argument('--exclude-depth',type=int,default=-1);ap.add_argument('--start',type=int,default=0);ap.add_argument('--stop',type=int);o=ap.parse_args();started=time.monotonic();gs,_=read_census(o.census);reg=Registry()
    for g in gs:assert reg.add(g['roots'],g['known'],{},1)==g['id']
    for f in o.previous:
        for row in json.loads(f.read_bytes()):add(reg,row,{})
    rows=iter(charts(reg.grids[o.start:o.stop],o.fresh_primes));counts=Counter();ww=[];sh=sha256();rh=sha256();logs=[];rec=sha256()
    while groups:=list(itertools.islice(rows,60)):
        wire=('\n'.join(' '.join(map(str,(i,*(data if o.fresh_primes else data[:-1])))) for i,gid,c,data,col,ks in groups)+'\n').encode()
        sh.update(wire);buf=subprocess.check_output([o.binary.resolve(),str(o.bound),str(o.depth),str(o.primes),str(o.exclude_bound),str(o.exclude_depth),*(['--drift'] if o.fresh_primes else [])],input=wire);rh.update(buf)
        hits=defaultdict(list);done=set()
        for line in buf.decode().splitlines():
            typ,i,*vv=line.split();i=int(i)
            if typ=='hit':hits[i].append(tuple(map(int,vv)));continue
            assert typ=='case' and len(hits[i])==int(vv[0]) and i not in done;done.add(i)
        assert done=={x[0] for x in groups}
        for i,gid,c,data,col,ks in groups:
            z=0;allv=set()
            for X,co in check(data,hits[i]):
                z+=1;t=X-c
                if all(rational_square(t+e) for e in col):
                    allv.add(t)
                    if t not in ks:
                        w=certificate([*ks,t],col);ww.append(dict(grid=gid,coefficients=co,offset=str(t),certificate=w));print('FIVE',gid,str(t),flush=True)
                        Path(str(o.out)+'.fifth.json').write_text(json.dumps(ww)+'\n')
            if o.exclude_bound<0 and not o.fresh_primes:assert allv>=set(ks)
            if o.fresh_primes:assert not allv.intersection(ks)
            row=[i,gid,len(hits[i]),z,len(allv)];rec.update((json.dumps(row)+'\n').encode())
            counts.update(cases=1,native_survivors=len(hits[i]),exact_distinct_x=z,marked_recoveries=len(allv.intersection(ks)))
        if counts['cases']%6000==0:print('presentations',counts['cases'],flush=True)
    st=dict(charts=len(reg.grids[o.start:o.stop]),start=o.start,stop=min(o.stop or len(reg.grids),len(reg.grids)),bound=o.bound,depth=o.depth,prime_count=o.primes,fresh_shifts=o.fresh_primes,
        excluded_inner_bound=o.exclude_bound,excluded_inner_depth=o.exclude_depth,signed_vectors=counts['cases']*((2*o.bound+1)**3*(o.depth+1)-max(0,2*o.exclude_bound+1)**3*max(0,o.exclude_depth+1)),counts=counts,source_sha256=[[f.name,sha256(f.read_bytes()).hexdigest()] for f in [o.census,*o.previous]],
        input_sha256=sh.hexdigest(),native_sha256=rh.hexdigest(),records_sha256=rec.hexdigest(),witnesses=ww,seconds=time.monotonic()-started)
    Path(str(o.out)+'.json').write_text(json.dumps(st,indent=2)+'\n');print(dict(counts),'full',len(ww),flush=True)
if __name__=='__main__':main()
