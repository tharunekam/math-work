"""Derive an effective all-terminal cap for every nonzero linear graft and optionally replay all terminals."""
import argparse
from collections import Counter
import hashlib
import json
from math import gcd,isqrt
from pathlib import Path
from subprocess import check_output
from quartic_to_linear_sextic import HERE,PELL,extend,read_signed,signed_to,upper_profiles
from quartic_to_sextic import v2


def profile_cap(r,s,old_d2,counts):
    r0,r1,r2,r4=r
    s0,s1,s2,s3=s
    e3=-r1*r2//4
    B3,old_d3=read_signed(e3,old_d2)
    bound=0
    for signed in signed_to(B3,old_d3):
        n=4*(e3-signed)
        if not n:continue
        k0=100
        while k0*n%(20*abs(r4)):k0*=10
        u0=k0*n//r4
        e5=-k0*r0*r1//4-u0*r2//4
        old_B1=5*(2*s0+1)*s1
        for L in {read_signed(e5,d4)[0]-k0*old_B1 for d4 in range(10)}:
            if L<=0:continue
            for z in range(v2(s3)+1):
                # W=V0*s3+V1*s2, V0 positive odd, V1 positive divisible by 2^(z+1).
                W,rem=divmod(10**z*L,5)
                if rem:continue
                step=2**(z+1)*s2
                g=gcd(step,2*s3)
                if (W-s3)%g:continue
                mod=2*s3//g
                base=((W-s3)//g*pow(step//g,-1,mod))%mod if mod>1 else 0
                w=base or mod
                value,rem=divmod(W-step*w,s3)
                if value<=0:continue
                assert not rem and value%2
                counts['positive_congruence_bounds']+=1
                bound=max(bound,value)
    return bound


def run(first,last,scan):
    c=Counter()
    raw=list(upper_profiles(first,last))
    limit=0
    for r,s,d,top in raw:
        v=profile_cap(r,s,d,c)
        if v:c['upper_profiles_with_positive_bound']+=1
        limit=max(v,limit)
    N=isqrt(10*limit*limit-1) if limit else 0
    data=dict(old_abs_r1=[first,last],upper_profiles=len(raw),positive_odd_V0_upper_bound=limit,
              absolute_A0_upper_bound=N,bound_counts=dict(c),unrestricted_terminal_replay=scan)
    binary=HERE/'.quintic-terminals'
    if scan:
        if N>900000000:raise ValueError('derived cap exceeds the supported terminal enumerator range')
        lines=check_output([str(binary),'1',str(N)],text=True).splitlines() if N else []
        rows=[];unique=[]
        for line in lines:
            s0,r0,d0,a0=map(int,line.split())
            V=2*s0+1
            if V>limit:continue
            assert read_signed((9-r0*r0)//8-a0,a0)==(5*s0*(s0+1),d0)
            unique.append([s0,r0,d0,a0])
            coprime=V
            while coprime%5==0:coprime//=5
            rows.extend((A,V,d0,a0,coprime) for A in (r0,-r0))
        counts=Counter();hits=[]
        for r,s,d,h in raw:
            hits.extend(extend(r,s,d,h,rows,counts))
        data.update(positive_roots_scanned=(N+1)//2,unfiltered_terminal_rows=len(lines),
                    terminal_rows_used=unique,extension_counts=dict(counts),hits=hits,
                    full_target_checked=False)
    files=[Path(__file__),HERE/'quartic_to_linear_sextic.py',HERE/'quartic_to_sextic.py',
           HERE/'quartic_linear_reconstruct.py',HERE/'quintic_terminals.cpp',PELL/'inverse_cubic.py',
           PELL/'inverse_cubic_shifts.py',PELL/'inverse_output.py']
    data['source_sha256']={p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in files}
    return data


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('first',type=int)
    parser.add_argument('last',type=int)
    parser.add_argument('--scan',action='store_true')
    args=parser.parse_args()
    assert 1<=args.first<=args.last
    print(json.dumps(run(args.first,args.last,args.scan),indent=2))
