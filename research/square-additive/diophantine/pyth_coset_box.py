"""Search signed boxes shifted by additional concordant-form generators, with full rational reconstruction."""
import argparse
from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
from hashlib import sha256
from itertools import product
import gzip,json,math,subprocess,time
from pathlib import Path
from asymmetric_report import certificate
from exotic_d1 import root
from exotic_elliptic import plus
from pyth_elliptic_box import build_curves,modpoint,prime_data,rational_multiple,reduce,relations,testmod
from transpose_search import rational_square

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--sources',type=Path,nargs='+',required=True)
    for n in ['engine','binary','out']:p.add_argument('--'+n,type=Path,required=True)
    for n,d in [('height',5000),('bound',60),('extra-points',4),('shift-multiples',2),('primes',24),('extra-primes',32)]:p.add_argument('--'+n,type=int,default=d)
    p.add_argument('--reuse-directions',type=Path);p.add_argument('--half-generators',action='store_true')
    o=p.parse_args();start=time.monotonic();curves,charts,used=build_curves(o.sources,o.half_generators)
    ms=sorted({c[0] for c in curves});required=''.join(f'{i} {m.numerator} {m.denominator}\n' for i,m in enumerate(ms))
    ds=Path(str(o.out)+'.direction.raw.gz') if o.reuse_directions is None else o.reuse_directions
    if o.reuse_directions is None:
        raw=subprocess.check_output([o.engine.resolve(),str(o.height)],input=required.encode())
        ds.write_bytes(gzip.compress(raw,mtime=0))
    else:raw=gzip.decompress(ds.read_bytes())
    vals=defaultdict(set)
    def num_dirs(h):
        return sum(2 for m in range(2,h+1) for n in range(1+(m%2),m,2) if math.gcd(m,n)==1)
    blocks=[]
    for line in raw.decode().splitlines():
        typ,*v=line.split();v=list(map(int,v))
        if typ=='block':blocks.append(v);continue
        i,n,d=v;t=F(n,d);m=ms[i]
        assert rational_square(1+t*t) and rational_square(1+(m*t)**2)
        vals[m].add(t);vals[m].add(1/(m*t))
    assert sum(b[1] for b in blocks)==len(ms)
    # When reusing a previous native stream the caller supplies its explicitly recorded height.
    if o.height<=5500:assert all(b[2]==num_dirs(o.height) for b in blocks)
    primes=[p for p in range(11,2000) if all(p%j for j in range(2,math.isqrt(p)+1))]
    payload=[];cases=[];families={};extra_points=0;notes=[];witnesses=[]
    for ix,curve in enumerate(curves):
        m,x,others,base,gid,pair=curve;A=1+m*m;B=m*m;fib=prime_data(curve,primes,o.primes+o.extra_primes)
        rel=relations(base,A,B,5);families[ix]=(A,B,base,fib,rel)
        span={None}
        mul=[[rational_multiple(P,n,A,B) for n in range(-3,4)] for P in base]
        for U,V,W in product(*mul):
            T=plus(plus(U,V,A,B),W,A,B)
            if T and T[0]:span.update((T[0],B/T[0]))
        pts=set();source=vals[m]
        for t in source:
            X=1/(t*t)
            if X not in span:pts.add(min(X,B/X))
        picked=[];Ls,Rs=charts[gid]
        for X in sorted(pts,key=lambda z:(max(z.numerator.bit_length(),z.denominator.bit_length()),z)):
            Q=(X,root(X)*root(X+1)*root(X+B))
            products=[plus(Q,Q2,A,B) for Q2 in picked]+[plus(Q,(Q2[0],-Q2[1]),A,B) for Q2 in picked]
            if any(T is None or T[0] in span for T in products):continue
            picked.append(Q)
            if len(picked)>=o.extra_points:break
        notes.append(dict(curve=ix,chart=gid,fixed_pair=list(map(str,pair)),direct_points=len(source),chosen_x=[str(T[0]) for T in picked]))
        for pi,Q in enumerate(picked):
            extra_points+=1
            for k in range(1,o.shift_multiples+1):
                shift=rational_multiple(Q,k,A,B)
                if shift is None:continue
                cid=len(cases);cases.append((ix,pi,k,shift));payload.append(f'{cid} {o.primes}')
                for p,m2,a,b,src in fib[:o.primes]:
                    ts=[*src,modpoint(shift,p)]
                    payload.append(' '.join(map(str,[p,m2,a,b,*[v for T in ts for v in ((-1,0) if T is None else T)]])))
    encoded=('\n'.join(payload)+'\n').encode();del payload
    before=time.monotonic();native=subprocess.check_output([o.binary.resolve(),str(o.bound),'--coset'],input=encoded)
    lane=Path(str(o.out)+'.raw.gz');lane.write_bytes(gzip.compress(native,mtime=0))
    elapsed=time.monotonic()-before;passed=defaultdict(list);summary={}
    for line in native.decode().splitlines():
        ty,*v=line.split();v=list(map(int,v))
        if ty=='pass':passed[v[0]].append((tuple(v[1:4]),v[4]));continue
        i,pr,B,n=v;assert pr==o.primes and B==o.bound and n==len(passed[i]);summary[i]=n
    assert len(summary)==len(cases)
    totals=dict(native_survivors=0,reduced=0,rational_evaluations=0,matching_candidates=0);result=[]
    for i,(ix,pi,coeff,shift) in enumerate(cases):
        A,B,base,fib,rel=families[ix];m,x,other,_,gid,pair=curves[ix];L,R=charts[gid];seen=set();exact=0;got=set()
        for vec,branch in passed[i]:
            v=reduce(vec,rel,False);key=v,branch
            if key in seen:continue
            seen.add(key)
            if not testmod(v,branch,fib[o.primes:],shift):continue
            T=shift
            for n,P in zip(v,base):T=plus(T,rational_multiple(P,n,A,B),A,B)
            exact+=1
            if T is None or T[0]<=0:continue
            assert T[1]*T[1]==T[0]*(T[0]+1)*(T[0]+B)
            X=B/T[0] if branch else T[0]
            if not all(rational_square(Z) for Z in [X,X+1,X+B,*[X+q*q for q in other]]):continue
            r=x*root(X);assert all(rational_square(r*r+u*u) for u in L);got.add(r)
            if r not in R:
                w=certificate([F(0),*[z*z for z in R],r*r],[F(0),*[z*z for z in L]])
                print('FIVE',ix,pi,coeff,v,branch,json.dumps(w),flush=True);witnesses.append(w)
        report=dict(case=i,curve=ix,extra_point=pi,shift=coeff,native_survivors=summary[i],reduced=len(seen),rational_evaluations=exact,matching_candidates=len(got),variable_legs=list(map(str,sorted(got))))
        result.append(report)
        for k in totals:totals[k]+=report[k]
    count=len(cases)*(2*o.bound+1)**3
    st=dict(source_charts=used,elliptic_presentations=len(curves),euclid_height=o.height,bound=o.bound,coefficient_vectors=count,halved_marked_basis=o.half_generators,
            maximum_extra_points=o.extra_points,maximum_shift=o.shift_multiples,direct_native_blocks=blocks,families=notes,extra_points=extra_points,cases=len(cases),
            native_primes=o.primes,additional_primes=o.extra_primes,direct_request_sha256=sha256(required.encode()).hexdigest(),directions_raw_sha256=sha256(raw).hexdigest(),
            native_request_sha256=sha256(encoded).hexdigest(),native_raw_sha256=sha256(native).hexdigest(),native_seconds=elapsed,total_seconds=time.monotonic()-start,
            counts=totals,checked_cases=result,witnesses=witnesses)
    Path(str(o.out)+'.json').write_text(json.dumps(st,separators=(',',':'))+'\n');print(len(cases),'cosets',count,'vectors',totals,len(witnesses),'full',flush=True)
if __name__=='__main__':main()
