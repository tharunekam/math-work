"""Exact search over translated near-full windows and every one/two changed large rows."""
from pathlib import Path
import sys,json,numpy as np,math,itertools,time
d=Path(__file__).parent;src=json.loads((d/'gap-769552.json').read_bytes())
res=src['residues'];H=src['gap']-1;B=10000;start=1-B;stop=H+B
flags=bytearray([1])*(105534);flags[:2]=bytes(2)
for k in range(2,math.isqrt(len(flags))+1):
    if flags[k]:flags[k*k::k]=bytes(len(flags[k*k::k]))
ps=[i for i,f in enumerate(flags)if f];assert len(res)==len(ps)
ct=np.zeros(stop-start+1,dtype=np.uint8)
for p,a in zip(ps,res):ct[(a-start)%p::p]+=1
holes=np.flatnonzero(ct==0)+start
assert not np.any((holes>=1)&(holes<=H))
sites={};doubles={}
for j,(p,a)in enumerate(zip(ps,res)):
    if p<=B:continue
    pos=np.arange(start+(a-start)%p,stop+1,p)
    one=pos[ct[pos-start]==1];two=pos[ct[pos-start]==2]
    # A pair of primes greater than B cannot cross-cover two private sites
    # of a single old row in the entire search hull, since B² > hull width.
    if sum((one>=1+B)&(one<=H-B))<=1:sites[j]=tuple(map(int,one));doubles[j]=tuple(map(int,two))
assert B*B>stop-start
res0=tuple(res);audit=dict(complete_search_band=B,covered_old=H,promising_large_primes=len(sites),lengths=[]);best=None
def test(length):
    upper=min(1+B,stop-length+1);possible=0;patterns=0
    for left in range(start,upper+1):
        right=left+length-1
        z=holes[np.searchsorted(holes,left):np.searchsorted(holes,right,side='right')]
        if len(z)>4:continue
        if not len(z):return left,tuple(res0)
        # Each changed row stays unique on each exterior arm, because they are at most B wide.
        if sum(z<1)>2 or sum(z>H)>2:continue
        possible+=1
        priv={k:[x for x in vv if left<=x<=right]for k,vv in sites.items()}
        candidates=[i for i,ss in priv.items()if len(ss)<=1]
        for j in candidates:
            if priv[j] or not all(int(u)%ps[j]==int(z[0])%ps[j] for u in z):continue
            chosen=list(res0);chosen[j]=int(z[0])%ps[j]
            hit=bytearray(length)
            for Q,A in zip(ps,chosen):
                ini=(A-left)%Q;hit[ini::Q]=bytes([1])*len(hit[ini::Q])
            assert all(hit)
            audit['lengths'].append(dict(length=length,success=True,left=left,rows=[ps[j]],checked_starts=possible))
            return left,chosen
        for j,k in itertools.combinations(candidates,2):
            p,q=ps[j],ps[k]
            unmet=(*map(int,z),*priv[j],*priv[k],*(u for u in doubles[j]if left<=u<=right and u%q==res0[k]))
            u=unmet[0]
            for first,second,f,g in [(j,k,p,q),(k,j,q,p)]:
                a=u%f;rest=[v for v in unmet if v%f!=a]
                if not rest:b=res0[second]
                elif all(v%g==rest[0]%g for v in rest):b=rest[0]%g
                else:continue
                chosen=list(res0);chosen[first]=a;chosen[second]=b
                # Direct independent replay of all integers of the whole interval.
                hit=bytearray(length)
                for Q,A in zip(ps,chosen):
                    ini=(A-left)%Q;hit[ini::Q]=b'\1'*len(hit[ini::Q])
                assert all(hit)
                audit['lengths'].append(dict(length=length,success=True,left=left,rows=[ps[first],ps[second]],checked_starts=possible))
                return left,chosen
            patterns+=1
    audit['lengths'].append(dict(length=length,success=False,starts_after_hole_bound=possible,pairs=patterns))
    return None
lower=H;upper=H+2*B+1
while upper-lower>1:
    mid=(lower+upper)//2;ans=test(mid)
    if ans:
        lower=mid;best=ans
    else:upper=mid
audit['largest_width']=lower
if best:
    left,rs=best
    def obstructed(n):return any(n%p==a for p,a in zip(ps,rs))
    lo=left-1;hi=left+lower
    while obstructed(lo):lo-=1
    while obstructed(hi):hi+=1
    normalized=[(a-lo)%p for p,a in zip(ps,rs)]
    assert not any(a==0 or a==(hi-lo)%p for p,a in zip(ps,normalized))
    (d/f'gap-{hi-lo}.json').write_text(json.dumps(dict(prime_count=len(ps),last_prime=ps[-1],gap=hi-lo,residues=normalized),separators=(',',':'))+'\n')
    audit['actual_gap']=hi-lo
(d/'shifted-pairs.json').write_text(json.dumps(audit,indent=2)+'\n')
print(audit)
