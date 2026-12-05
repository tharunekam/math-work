"""Exact continuous endpoint envelopes for balanced induced five-cycles of the Vega graph."""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from hashlib import sha256
from math import isqrt
from pathlib import Path
import argparse
import json
from c00_ray_optimum import N
from ray_bernstein import interval

V=range(13)
NEIGHBORS=[sum(1<<i for i in ns) for ns in N]
FULLMASK=(1<<13)-1

def val(co,t):
    a,b,c=co
    return a+t*(b+t*c)

def min_quad(co,l,h):
    a,b,c=co
    pts=[l,h]
    if c>0:
        v=Q(-b,2*c)
        if l<v<h:
            pts.append(v)
    return min((val(co,p),p) for p in pts)

@lru_cache(maxsize=None)
def domain(nc,no,high):
    m0=26*nc
    m1=10*(nc+no)
    return interval(65-m0,65-m1,26*high+m0-65,10+m1-65)

def policies(support):
    outside=FULLMASK^support
    stats=[(0,0,0)]*8192
    for mask in range(1,8192):
        bit=mask&-mask
        v=bit.bit_length()-1
        rest=mask^bit
        a,b,c=stats[rest]
        ns=rest&NEIGHBORS[v]
        h=(ns&support).bit_count()
        o=(ns&outside).bit_count()
        stats[mask]=(a+h,b+o,c) if bit&support else (a,b+h,c+o)
    groups={}
    cnt=0
    for mask,(k,kx,k0) in enumerate(stats):
        nc=(mask&support).bit_count()
        no=(mask&outside).bit_count()
        ax,bx=65-26*nc,16*nc-10*no
        for p in V:
            bp=1<<p
            if mask&bp:
                continue
            I=domain(nc,no,int(bool(support&bp)))
            if I is None:
                continue
            cnt+=1
            ns=mask&NEIGHBORS[p]
            ni=(ns&support).bit_count()
            nz=(ns&outside).bit_count()
            ay,by=26*ni,10*nz-16*ni
            coeff=(676*k+ax*ay,-832*k+260*kx+ax*by+bx*ay,
                   256*k-160*kx+100*k0+bx*by)
            groups.setdefault((I,coeff),(mask,p))
    assert cnt==24458
    return groups

def rational_crossings(diff,l,h):
    a,b,c=diff
    if c==0:
        return [] if b==0 else [r for r in [Q(-a,b)] if l<r<h]
    D=b*b-4*c*a
    if D<0:
        return []
    z=isqrt(D)
    if z*z!=D:
        return None
    return sorted(set(r for r in [Q(-b-z,2*c),Q(-b+z,2*c)] if l<r<h))

def solve(support):
    groups=policies(support)
    cuts=sorted({x for I,co in groups for x in I})
    checked=Counter()
    uncertain=[]
    segments=[]
    def divide(l,h,allowed):
        t=(l+h)/2
        chosen=min(allowed,key=lambda item:(val(item[0],t),item[0],item[1]))
        cost,wit=chosen
        bad=[]
        for co,w in allowed:
            diff=tuple(x-y for x,y in zip(co,cost))
            q,p=min_quad(diff,l,h)
            checked['candidate_interval_checks']+=1
            if q<0:
                roots=rational_crossings(diff,l,h)
                bad.append((q,p,co,roots))
        if not bad:
            segments.append((l,h,cost,wit))
            return
        eligible=[r for _,_,_,rs in bad if rs is not None for r in rs]
        if not eligible:
            uncertain.append((str(l),str(h),list(cost),[(str(q),str(p),list(co)) for q,p,co,_ in sorted(bad)[:3]]))
            return
        cut=min(eligible,key=lambda r:abs(r-t))
        divide(l,cut,allowed)
        divide(cut,h,allowed)
    for l,h in zip(cuts,cuts[1:]):
        allowed=[(co,w) for (I,co),w in groups.items() if I[0]<=l and h<=I[1]]
        divide(l,h,allowed)
    if uncertain:
        return {'support':support,'unresolved_intervals':uncertain,'resolved_intervals':len(segments)}
    # Coalesce formula pieces, while retaining the actual witness schedule separately.
    pieces=[]
    witnesses=[]
    for l,h,co,w in segments:
        if pieces and pieces[-1][2]==co:
            pieces[-1]=(pieces[-1][0],h,co)
        else:
            pieces.append((l,h,co))
        if witnesses and witnesses[-1][2:]==(co,w):
            witnesses[-1]=(witnesses[-1][0],h,co,w)
        else:
            witnesses.append((l,h,co,w))
    assert pieces[0][0]==0 and pieces[-1][1]==1
    # The final comparisons include singleton domains and every shared endpoint.
    n=0; vertices=0
    for (I,co),w in groups.items():
        for l,h,target in pieces:
            lo,hi=max(I[0],l),min(I[1],h)
            if hi<lo:
                continue
            diff=tuple(x-y for x,y in zip(co,target))
            q,where=min_quad(diff,lo,hi)
            assert q>=0,(support,I,co,lo,hi,target,q)
            vertices+=lo<where<hi
            n+=1
    for (l,h,co),(l2,h2,co2) in zip(pieces,pieces[1:]):
        assert h==l2 and val(co,h)==val(co2,l2)
    for l,h,co,w in witnesses:
        assert any(w==wp and co==v and I[0]<=l<=h<=I[1] for (I,v),wp in groups.items())
    def encode(rows):
        return [[str(l),str(h),list(co),*args] for l,h,co,*args in rows]
    minimum=min((v/16900,t) for l,h,co in pieces for v,t in [min_quad(co,l,h)])
    start=val(pieces[0][2],0)/Q(16900)
    end=val(pieces[-1][2],1)/Q(16900)
    assert start==Q(1,50) and end==Q(3,169)
    return {'support':support,'full_candidates':53248,'feasible_candidates':24458,
            'distinct_energy_domain_pairs':len(groups),'closed_comparisons':n,
            'interior_stationary_minima_checked':vertices,'proposal_comparisons':checked['candidate_interval_checks'],
            'energy_denominator':16900,'formula':encode(pieces),'attaining_policies':encode(witnesses),
            'minimum':str(minimum[0]),'one_minimizer':str(minimum[1]),'left_endpoint':str(start),'right_endpoint':str(end)}

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('output',type=Path)
    p.add_argument('support',type=int,nargs='*',default=[242,481,482,1264,2226,2465,2466,2849,3248,6433,6434,7312])
    a=p.parse_args()
    a.output.mkdir(parents=True,exist_ok=True)
    for s in a.support:
        rec=solve(s)
        (a.output/(str(s)+'.json')).write_text(json.dumps(rec,indent=2)+'\n')
        print(s,'unresolved' if 'unresolved_intervals' in rec else 'validated',
              len(rec.get('formula',rec.get('unresolved_intervals',[]))),rec.get('minimum',''),flush=True)
