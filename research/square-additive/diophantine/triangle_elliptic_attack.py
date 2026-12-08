"""Search all ten elliptic quotients of the unique joint-gauge pairwise-five triangle."""
import argparse,itertools,json,math,subprocess,time
from collections import Counter,defaultdict
from fractions import Fraction as F
from functools import lru_cache
from hashlib import sha256
from pathlib import Path
from asymmetric_report import certificate
from exotic_d1 import root
from exotic_elliptic import plus
from marked_four_lattice import good,small_relations
from pyth_elliptic_box import modpoint,modrat,rational_multiple,reduce
from transpose_search import rational_square

def lift(t,c,l,r,halves):
    x=t+c;sa,sb,sc=map(root,(x,x+l,x+r));P=(x,sa*sb*sc)
    if not halves:return P
    a,b,z=-sa,sb,sc;v=a*b+b*z+z*a
    H=(x+v,-P[1]-(a+b+z)*v);A,B=l+r,l*r
    assert H[1]**2==H[0]*(H[0]+l)*(H[0]+r) and plus(H,H,A,B)==P
    return H

def shifts(pts,B,A,C):
    partial={None}
    for P in pts:
        old=partial
        mult=[rational_multiple(P,n,A,C) for n in range(-B,B+1)]
        partial={plus(T,S,A,C) for T in old for S in mult}
    return [None,*sorted({(x,abs(y)) for T in partial if T is not None for x,y in [T]})]

def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--source',type=Path,required=True);ap.add_argument('--binary',type=Path,required=True);ap.add_argument('--out',type=Path,required=True)
    ap.add_argument('--bound',type=int,default=24);ap.add_argument('--depth',type=int,default=17);ap.add_argument('--extra-bound',type=int,default=5);ap.add_argument('--halves',action='store_true');ap.add_argument('--primes',type=int,default=24);ap.add_argument('--more',type=int,default=36)
    o=ap.parse_args();start=time.monotonic();source=json.loads(o.source.read_bytes());assert len(source)==1
    z=source[0];rows=sorted(map(F,z['five_rows']));full=sorted(map(F,z['common_columns']));partial=sorted({F(x) for group in z['fringe_columns'] for x in group})
    assert len(rows)==5 and len(full)==4 and len(partial)==4 and all(sum(rational_square(x+r) for r in rows)==4 for x in partial)
    ps=[p for p in range(11,2000) if all(p%i for i in range(2,math.isqrt(p)+1))];report=[];tot=Counter();ws=[];ih=sha256();rh=sha256()
    for i,(c,u,v) in enumerate(itertools.combinations(rows,3)):
        l,r=u-c,v-c;A,C=l+r,l*r;a,b=[g-c for g in rows if g not in (c,u,v)]
        known=[lift(t,c,l,r,o.halves) for t in full];exs=[lift(t,c,l,r,o.halves) for t in partial if all(rational_square(t+g) for g in [c,u,v])]
        drift=shifts(exs,o.extra_bound,A,C);rel=small_relations(known,A,C,3);fib=[]
        for p in ps:
            if any(t.denominator%p==0 for t in [l,r,a,b]):continue
            ll,rr,aa,bb=[modrat(t,p) for t in (l,r,a,b)]
            if not ll or not rr or ll==rr:continue
            fib.append((p,ll,rr,aa,bb,[modpoint(P,p) for P in known]))
            if len(fib)==o.primes+o.more:break
        hits0=0;nexact=0;recover=set();tested=set()
        @lru_cache(None)
        def mul(j,n):return rational_multiple(known[j],n,A,C)
        for base in range(0,len(drift),32):
            batch=drift[base:base+32];lines=[]
            for k,Q in enumerate(batch,base):
                lines.append(f'{k} {o.primes}')
                for p,ll,rr,aa,bb,pts in fib[:o.primes]:
                    pp=[*pts,modpoint(Q,p)]
                    lines.append(' '.join(map(str,[p,ll,rr,aa,bb,*[n for T in pp for n in ((-1,0) if T is None else T)]])))
            wire=('\n'.join(lines)+'\n').encode();ih.update(wire)
            raw=subprocess.check_output([o.binary.resolve(),str(o.bound),str(o.depth),'0','--coset'],input=wire);rh.update(raw);passes=defaultdict(list);done=set()
            for line in raw.decode().splitlines():
                tag,s,*v=line.split();idx=int(s)
                if tag=='p':passes[idx].append((tuple(map(int,v[:4])),int(v[4])));continue
                assert tag=='g' and int(v[0])==len(passes[idx]);done.add(idx)
            assert done==set(range(base,base+len(batch)))
            for j,Q in enumerate(batch,base):
                hits0+=len(passes[j]);seen=set()
                for vec,br in passes[j]:
                    co=reduce(vec,rel,False)
                    if (co,br) in seen:continue
                    seen.add((co,br))
                    if not good(co,br,fib[o.primes:],Q):continue
                    t=Q
                    for h,n in enumerate(co):t=plus(t,mul(h,n),A,C)
                    if t is None or br and not t[0]:continue
                    x=C/t[0] if br else t[0];y=x-c
                    if y in tested:continue
                    tested.add(y);nexact+=1
                    if not all(rational_square(y+aa) for aa in rows):continue
                    recover.add(y)
                    if y not in full:
                        w=certificate(rows,[*full,y]);ws.append(dict(curve=i,offset=str(y),certificate=w));print('FIVE',str(y),flush=True)
                        Path(str(o.out)+'.fifth.json').write_text(json.dumps(ws)+'\n')
        assert set(full)<=recover
        h=dict(curve=i,fixed=list(map(str,[c,u,v])),extra_generators=len(exs),distinct_shifts=len(drift),nominal_extra_vectors=(2*o.extra_bound+1)**len(exs),
            marked_vectors=len(drift)*(2*o.bound+1)**3*(2*o.depth+1),native_survivors=hits0,unique_rational_evaluations=nexact,recovered=list(map(str,sorted(recover))))
        report.append(h);tot.update({k:h[k] for k in ['distinct_shifts','marked_vectors','native_survivors','unique_rational_evaluations']})
        print(i,len(exs),len(drift),hits0,nexact,len(recover),flush=True)
    st=dict(source_sha256=sha256(o.source.read_bytes()).hexdigest(),halved_generators=o.halves,marked_bound=o.bound,marked_depth=o.depth,extra_bound=o.extra_bound,primes=o.primes,additional_primes=o.more,
            input_sha256=ih.hexdigest(),raw_sha256=rh.hexdigest(),totals=tot,curves=report,witnesses=ws,seconds=time.monotonic()-start)
    Path(str(o.out)+'.json').write_text(json.dumps(st,indent=2)+'\n');print(dict(tot),'witnesses',len(ws),flush=True)
if __name__=='__main__':main()
