"""Rebase a finite set of rational marks by all three branch divisibility constraints."""
from fractions import Fraction as F
from itertools import combinations
from functools import reduce
from math import gcd,lcm,prod,isqrt,ceil
from pathlib import Path
import json,gzip
from sympy import divisors
from explore import D,pool

def rgcd(a,b):return F(gcd(a.numerator,b.numerator),lcm(a.denominator,b.denominator))
def rlcm(ds):return F(lcm(*(a.numerator for a in ds)),gcd(*(a.denominator for a in ds)))
def exact_square(v):return v>=0 and isqrt(v.numerator)**2==v.numerator and isqrt(v.denominator)**2==v.denominator

def bases(roots,marks,divisor_method=False):
    roots=sorted(map(F,roots));marks=sorted(map(F,marks))
    assert len(roots)==3 and len(set(roots))==3 and len(marks)>0 and marks[0]>roots[-1]
    lo,mid,hi=roots;Gs=[reduce(rgcd,(x-r for x in marks)) for r in roots]
    if divisor_method:
        den=lcm(Gs[0].denominator,Gs[1].denominator,(mid-lo).denominator)
        aa,bb,dd=(int(den*x) for x in [Gs[0],Gs[1],mid-lo])
        content=gcd(gcd(aa,bb),dd);a,b,d=(x//content for x in (aa,bb,dd))
        qset=set()
        for u in divisors(a*b):
            if u>=a or (a-u)%d:continue
            v=a*b//u
            if v<=b or (v-b)%d:continue
            k1,k2=(a-u)//d,(v-b)//d
            q=lo+Gs[0]/k1
            assert q==mid+Gs[1]/k2
            qset.add(q)
    else:
        ends=[ceil(g/(hi-r))-1 for r,g in zip(roots[:2],Gs[:2])]
        i=ends.index(min(ends));qset={roots[i]+Gs[i]/k for k in range(1,ends[i]+1)}
    size0=len(qset)
    qset={q for q in qset if hi<q<marks[0] and all((g/(q-r)).denominator==1 for g,r in zip(Gs,roots))}
    models=[];representative=prod(marks[0]-r for r in roots)
    for q in sorted(qset):
        f=prod(q-r for r in roots)
        if not exact_square(f/representative):continue
        step=rlcm([q-r for r in roots]);aa=sorted(step/(q-r) for r in roots)
        hh=[(x-q)/step for x in marks]
        assert all(i.denominator==1 and i>0 for i in [*aa,*hh])
        abc=[int(a) for a in aa];xs=[int(x) for x in hh]
        assert all(exact_square(F(prod(1+a*x for a in abc))) for x in xs)
        models.append(dict(q=str(q),step=str(step),abc=abc,x=xs))
    return dict(first_two_or_one_candidates=size0,three_root_bases=sorted(map(str,qset)),models=models)
def family_report(r):
    roots=list(map(F,r['roots']));gens=[tuple(map(F,p)) for p in r['generators']]
    pts=pool(gens,roots,3,512);lo,mid,hi=roots
    exterior=sorted(x for x in pts if x>hi);edges=0;actual=0;full=0;details=[]
    for a,b in combinations(exterior,2):
        if rgcd(a-lo,b-lo)<=hi-lo:continue
        edges+=1;res=bases(roots,[a,b]);actual+=len(res['models']);full+=len(res['three_root_bases'])
        details.append(dict(marks=[str(a),str(b)],**res))
    assert edges==r['expanded']['metrics']['edges'] and actual==0
    return dict(v=r['v'],necessary_pairs=edges,all_branch_integral_bases=full,verified_models=actual,pairs=details)
if __name__=='__main__':
    abc=[1,5,26];C=prod(abc);r=[-a*b for a,b in combinations(abc,2)];xs=[1,4,24,97,17480760]
    c1=bases(r,[C*x for x in xs]);c2=bases(r,[C*x for x in xs],True)
    assert c1['models']==c2['models']==[dict(q='0',step='130',abc=abc,x=xs)]
    assert c1['three_root_bases']==c2['three_root_bases']
    rs=json.loads(gzip.decompress((D/'pilot.json.gz').read_bytes()))['rows']
    found=[family_report(row) for row in rs if 'expanded' in row]
    out=dict(known_five_control=c1,known_five_divisors=c2,split_rank_six_cases=found)
    (D/'branch-lattice.json').write_text(json.dumps(out,indent=2)+'\n')
    print([(r['v'],r['necessary_pairs'],r['all_branch_integral_bases'],r['verified_models'])for r in found])
