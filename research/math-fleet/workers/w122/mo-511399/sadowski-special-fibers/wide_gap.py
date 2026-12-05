"""Prove all-height bounds without Mordell-Weil generators by pairing complete Pell orbits."""
from fractions import Fraction
from itertools import combinations
from math import isqrt,prod
from hashlib import sha256
import json,sys
from flint import arb,ctx
from sympy import factorint
from exact_log import convergents
from fast_project import fast_records
from paired_pell import make_leg
from short_units import short_unit
from long_pell import large_unit,long_records
from flint import fmpz
import pell_fibers,w10_follow
from prescribed_rank import root
from census_height import verified_model

def start_bound(abc):
    # The explicit short-Weierstrass bound is independent of generators.
    a,b,c=abc;roots=[a*b,a*c,b*c];d=sum(roots);e=sum(x*y for x,y in combinations(roots,2))
    disc=prod((x-y)**2 for x,y in combinations(roots,2));D=9**6*disc;S=81*e-27*d*d
    L=lambda z:3*len(str(z))
    c1=11*(isqrt(D)+1)*(8+L(D))**4;c2=10**4*max(16*S*S,256*D)
    assert 5*10**64*c1*L(c1)*(c1+L(c2))<10**200
    assert max(abc)<180001

ctx.prec=2350
K=10**630
M=10**201
def interval(v):
    # Enclose each logarithm ratio on a fixed rational grid; endpoint integers are exact.
    q=(v*K).lower().floor().unique_fmpz();w=(v*K).upper().ceil().unique_fmpz()
    assert q is not None and w is not None;return int(q),int(w)
def seedlogs(leg):
    D=arb(leg['D']).sqrt();k=leg['k'];ans=[]
    for x,y in leg['seeds']:
        L=(arb(x)+abs(y)*D).log()
        ans.append(L if y>=0 else 2*arb(k).log()-L)
    return ans

def paircheck(first,second,exponent_bound=M):
    a,b=first,second
    assert a['D']!=b['D'] and a['h']*b['k']!=b['h']*a['k']
    E=(arb(a['E'])+a['F']*arb(a['D']).sqrt()).log();F=(arb(b['E'])+b['F']*arb(b['D']).sqrt()).log();assert E>1 and F>1
    T=interval(E/F);qs=[]
    low=max(212,len(str(exponent_bound))+10);high=max(280,low+68)
    for p,q in convergents(Fraction(sum(T),2*K)):
        if q>10**high:break
        if q<10**low:continue
        upper=max(abs(q*t-p*K) for t in T)
        if exponent_bound*upper<K//1000:qs.append((p,q,upper))
    assert qs
    left=seedlogs(a);right=seedlogs(b);constant=(arb(b['h'])/a['h']).log();digest=sha256();largest=0;count=0
    for x in left:
        for y in right:
            lo,hi=interval((constant+x-y)/F)
            for p,q,upper in qs:
                k=(q*(lo+hi)+K)//(2*K);d=q*lo-k*K;f=q*hi-k*K
                if d*f<=0 or 2*max(abs(d),abs(f))>K:continue
                if min(abs(d),abs(f))-exponent_bound*upper<=K//1000:continue
                largest=max(q,largest);count+=1;digest.update(f'{p},{q},{k}\n'.encode());break
            else:raise ValueError('unresolved gap for a pair of representatives')
    assert count==len(left)*len(right)
    return dict(pairs=count,max_q=str(largest),gap_digest=digest.hexdigest())

def run(idx,select):
    rec=json.loads((root/f'wide-paired-{idx}.json').read_bytes());abc=rec['abc'];start_bound(abc);z=rec['classes'][select];ops=z['legs']
    if len(ops)<2:raise ValueError('second Pell unit not yet found')
    legs=[]
    for bits,D,i,j,period in ops[:2]:
        assert D>1;E,F,k=(large_unit if bits>40000 else short_unit)(D,rec['limit']);assert k==period and E.bit_length()==bits
        if bits>40000:
            a,b=abc[i],abc[j];n=b-a;h=2*a*b;seeds={(n,0)}
            limit=int(((fmpz(n)**2*(fmpz(E)+1))//2).isqrt())
            for u,v in long_records(D,n,factorint(n),limit):seeds.update(((u,v),(u,-v)))
            l=dict(a=a,b=b,k=n,h=h,g=a+b,D=D,E=E,F=F,seeds=sorted(seeds))
        else:l=make_leg(abc[i],abc[j],D,E,F)
        assert l['h']>l['k'] and l['h']>=l['g']
        legs.append(l)
    proof=paircheck(*legs)
    # For x>=8, the logarithm of the quotient has absolute value <=8/x.
    # The grid proof gives absolute value >1/(1000q), with q<=10^280.
    assert 8000*int(proof['max_q']) < 10**285
    z=dict(index=idx,abc=abc,squarefree=z['squarefree'],curve_rank_upper=rec['rank'],legs=[dict(D=l['D'],seed_count=len(l['seeds']),unit_bits=l['E'].bit_length(),unit_sha256=sha256(fmpz(l['E']).str().encode()).hexdigest()) for l in legs],**proof)
    (root/f'wide-gap-{idx}-{select}.json').write_text(json.dumps(z,separators=(',',':'))+'\n');print(idx,select,proof['pairs'],[len(l['seeds']) for l in legs],flush=True)

if __name__=='__main__':
    idx=int(sys.argv[1]);length=len(json.loads((root/f'wide-paired-{idx}.json').read_bytes())['classes'])
    for j in (map(int,sys.argv[2:]) if len(sys.argv)>2 else range(length)):
        if not (root/f'wide-gap-{idx}-{j}.json').exists():run(idx,j)
