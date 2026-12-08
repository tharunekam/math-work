"""Replay every recorded local obstruction from the original graph matrix, then audit global roots."""
import argparse
import gzip
import hashlib
import itertools
import json
import math
import subprocess
import time
from fractions import Fraction as F
from pathlib import Path

from genus_two_intersections import sqrtq
from pade_scan import sources

def main():
    p=argparse.ArgumentParser(description=__doc__)
    for name in ['source','exact','out','binary']:p.add_argument('--'+name,type=Path,required=True)
    p.add_argument('--directory',type=Path,default=Path('.'));p.add_argument('--only-extra',action='store_true')
    o=p.parse_args();start=time.monotonic();s=json.loads(o.source.read_bytes());ex=json.loads(o.exact.read_bytes())
    paths=[o.directory/a[0] for a in s['inputs']];assert all(hashlib.sha256(p.read_bytes()).hexdigest()==sha for p,(_,sha) in zip(paths,s['inputs']))
    prev=[p for p in paths[1:] if p.suffix=='.json'];extra=[p for p in paths[1:] if p.suffix=='.gz']
    work=sources(paths[0],prev,extra,o.only_extra)
    assert len(work)==s['oriented_cores'];passed=left=0;stream=hashlib.sha256()
    raw=o.source.with_suffix('.raw.gz')
    with gzip.open(raw,'rb') as rd:
        for group in itertools.batched(enumerate(work),128):
            chunks=[]
            for i,(t,c) in group:
                token=rd.readline();stream.update(token);mark=list(map(int,token.split()[1:]));assert mark.pop(0)==i;it=iter(mark)
                keys=[-1 if any(t[j]+b==0 or t[k]+b==0 for b in c) else next(it) for j in range(4) for k in range(j,4)]
                assert next(it,None) is None
                chunks.append(' '.join(map(str,[i,*t,*c,*keys])))
            v=subprocess.check_output([o.binary.resolve()],input=('\n'.join(chunks)+'\n').encode());a,b=map(int,v.split());passed+=a;left+=b
        assert not rd.readline() and stream.hexdigest()==s['raw_sha256']
    assert passed+left==s['supports'] and left==len(s['unresolved'])==ex['checked'] and not ex['identically_zero']
    from pade_exact import model
    from sympy import Poly,ZZ,Symbol
    x=Symbol('x');params=0;checked=0;simple_branch_repeats=0;constants=0;prime_certs=0;factor_certs=0
    for data,res in zip(s['unresolved'],ex['records'],strict=True):
        _,_,tt,cc,ij=data;t=[int(F(v)*res[1]) for v in tt];c=[int(F(v)*res[1]) for v in cc];m=[1]*4
        for i in ij:m[i]+=1
        coeff,_,_=model(t,c,m);assert len(coeff)-1==res[2]
        assert hashlib.sha256(json.dumps(list(map(str,coeff)),separators=(',',':')).encode()).hexdigest()==res[3]
        P=Poly.from_list(coeff[::-1],gens=x,domain=ZZ);roots=list(map(F,res[4]));params+=len(roots)
        for r in roots:
            divisor=Poly.from_list([r.denominator,-r.numerator],gens=x,domain=ZZ);assert P.rem(divisor).is_zero
            while P.degree() and P.rem(divisor).is_zero:P=P.exquo(divisor)
        if P.degree()==0:constants+=1
        else:
            # A zero-free finite affine reduction with nonzero leading coefficient also excludes poles.
            from sympy import primerange
            rr=True
            for q in primerange(3,700):
                if not int(P.LC())%q:continue
                a=[int(v)%q for v in P.all_coeffs()];modpow=lambda z:sum(v*pow(z,len(a)-1-k,q) for k,v in enumerate(a))%q
                if all(modpow(z) for z in range(q)):rr=False;break
            if rr:
                assert not P.ground_roots();factor_certs+=1
            else:prime_certs+=1
        good=[str(C) for C in roots if all(v+C>=0 and math.isqrt((v+C).numerator)**2==(v+C).numerator and math.isqrt((v+C).denominator)**2==(v+C).denominator for v in t)]
        assert good==[z[0] for z in res[6]];checked+=len(good)
        for C,data in res[6]:
            v=F(C)
            # In this corpus every parameter passing the four square tests is a
            # new simple branch with two or three prescribed contacts.
            assert v not in c and any(v+a==0 and k>1 for a,k in zip(t,m)) and not data
            assert all(b!=v for b in c) and len(set(c))==4
            simple_branch_repeats+=1
    result=dict(source_sha256=hashlib.sha256(o.source.read_bytes()).hexdigest(),exact_sha256=hashlib.sha256(o.exact.read_bytes()).hexdigest(),rank_obstructions=passed,global_norm_cases=left,rational_parameter_occurrences=params,four_square_occurrences=checked,repeated_simple_branch=simple_branch_repeats,residual_constant=constants,residual_prime=prime_certs,residual_ZZ_factorization=factor_certs,seconds=time.monotonic()-start)
    o.out.write_text(json.dumps(result,indent=2)+'\n');print(result,flush=True)
if __name__=='__main__': main()
