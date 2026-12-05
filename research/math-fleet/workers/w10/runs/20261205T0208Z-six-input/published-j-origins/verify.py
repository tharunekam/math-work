"""Independent reconstruction of all-height families and exact agreement of both scans."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import gcd,isqrt,prod
import gzip,json
from sympy import divisors
from origins import HERE,BASE,corpus

def model_rows(name):
    rows={}
    for l in gzip.open(HERE/name,'rt'):
        B,C,a,b,c,*xs=map(int,l.split());k=(a,b,c)
        assert k not in rows and 0<a<b<c and gcd(*k)==1
        assert Q(c*(b-a),b*(c-a))==Q(B,C)
        rows[k]=Q(B,C),xs
    return rows

def pell_rows(name):
    rows={}
    for l in gzip.open(HERE/name,'rt'):
        r=json.loads(l);abc=tuple(r['abc'])
        assert abc not in rows and r['status'] in ('completed','inherited')
        marks=r['marks']
        assert sorted({x for x,y in marks})==[x for x,y in marks]
        assert all(0<x<=10**100 and y>0 and y*y==prod(1+s*x for s in abc) for x,y in marks)
        rows[abc]=marks
    return rows

def independent_singly(B,C):
    D=C-B;out=set()
    for A,U,V in product(divisors(D),divisors(C),divisors(B)):
        # Substitute (hA,hU,V), (hA,U,hV), (A,hU,hV) directly in the root ratio.
        candidates=((V*(C*A-D*U),B*A*U,(1,1,0)),
                    (U*(D*V+B*A),C*A*V,(1,0,1)),
                    (A*(C*V-B*U),D*U*V,(0,1,1)))
        for num,den,pair in candidates:
            h,err=divmod(num,den)
            if err or h<=0:continue
            a,b,c=(k*(h if flag else 1) for k,flag in zip((A,U,V),pair))
            if not 0<a<b<c or gcd(a,gcd(b,c))!=1:continue
            if sum(x>1 for x in (gcd(a,b),gcd(a,c),gcd(b,c)))>1: continue
            assert Q(c*(b-a),b*(c-a))==Q(B,C)
            out.add((a,b,c))
    return out

def independent_regular(B,C):
    D=C-B;out={}
    for h in divisors(C*D):
        if not C*D<h*h or h>=C:continue
        r=Q(h,D)
        a,b=r.denominator,r.numerator
        c=Q(B*a*b,C*a-D*b);a,b,c=a*c.denominator,b*c.denominator,c.numerator
        q,v=divmod(c-a-b,a*b)
        if v==0 and q>0:out[a,b,c]=q
    return out

def is_isomorphic(abc,r,source):
    roots=[Q(-1,a) for a in source]; lo,mid,hi=roots
    if (mid-lo)/(hi-lo)!=r: lo,hi=hi,lo
    a,b,c=abc;O=Q(r.numerator*b,b-a)
    w=lo+(hi-lo)*O/r.denominator
    F=prod(1+s*w for s in source)
    return F>0 and isqrt(F.numerator)**2==F.numerator and isqrt(F.denominator)**2==F.denominator

def main():
    cfg=corpus()
    low=model_rows('origins.tsv.gz');singly=model_rows('one-shared.tsv.gz')
    independent=model_rows('low-independent.tsv.gz')
    assert {k:r for k,(r,_) in low.items()}=={k:r for k,(r,_) in independent.items()}
    for k in set(low)&set(singly):assert low[k]==singly[k]
    both=dict(low);both.update(singly)
    gm={}
    for l in gzip.open(HERE/'mark-independent.tsv.gz','rt'):
        a,b,c,*xs=map(int,l.split());k=(a,b,c)
        assert k not in gm;gm[k]=xs
    assert gm=={k:xs for k,(_,xs) in both.items()}
    reg=json.loads((HERE/'regular.json').read_bytes())
    cop=json.loads((HERE/'coprime.json').read_bytes());all_cop=set()
    for r in cfg:
        keys=independent_singly(*r.as_integer_ratio())
        assert keys=={k for k,(s,_) in singly.items() if s==r}
        assert independent_regular(*r.as_integer_ratio())=={tuple(z['abc']):z['q'] for z in reg[str(r)]}
        pairwise={k for k in keys if prod(gcd(k[i],k[j]) for i,j in [(0,1),(0,2),(1,2)])==1}
        assert pairwise=={tuple(z['abc']) for z in cop[str(r)]};all_cop.update(pairwise)
    assert not any(v['double_mark'] for w in cop.values() for v in w)
    shifted_checks=0;infinity=0;shifted_hits=[]
    for abc in singly:
        for z in abc:
            u,v=[h for h in abc if h!=z]
            den=z*(z-u-v)**2
            shifted_checks+=1
            if not den:
                infinity+=1
                continue
            x,rem=divmod(4*(z-u)*(z-v)-(z-u-v)**2,den)
            if not rem and x>0:
                value=prod(1+s*x for s in abc);y=isqrt(value);assert y*y==value
                shifted_hits.append([abc,z,x,y])
    assert not shifted_hits
    p=pell_rows('pell.jsonl.gz');p0=pell_rows('shared-class-pell.jsonl.gz');extra=pell_rows('exceptional-pell.jsonl.gz')
    prior_shapes=set()
    for line in gzip.open(BASE/'fixed-j-origin/independent-replay.tsv.gz','rt'):
        B,C,a,b,c,*xs=map(int,line.split())
        if C==125 and B in (21,104) and a<=1024:prior_shapes.add((a,b,c))
    assert set(p0)==prior_shapes
    assert set(p)==set(low) and set(p).isdisjoint(p0)
    for k,marks in p.items():assert [x for x,y in marks if x<=32768]==gm[k]
    for k,marks in extra.items():assert [x for x,y in marks if x<=32768]==gm[k]
    assert set(extra)==all_cop|{k for k,(_,xs) in singly.items() if xs}
    for k,marks in extra.items():
        if k in p:assert p[k]==marks
        if k in p0:assert p0[k]==marks
    ps=p|p0
    controls={tuple(r['abc']):r['marks'] for r in json.loads((BASE/'published/table.json').read_bytes())}
    assert all(ps[k]==v for k,v in controls.items())
    for k in ps:
        a,b,c=k;r=Q(c*(b-a),b*(c-a));both.setdefault(k,(r,[]))
    def stats(rows):
        return {'models':len(rows),'number_of_positive_marks':dict(Counter(len(z) for z in rows.values()))}
    classifications=Counter()
    for k,(r,xs) in both.items():
        iso=is_isomorphic(k,r,cfg[r])
        classifications['source_Q_isomorphic' if iso else 'nontrivial_quadratic_twist']+=1
    marked_twists=[{'abc':k,'marks':marks} for k,marks in (ps|extra).items() if marks and not is_isomorphic(k,Q(k[2]*(k[1]-k[0]),k[1]*(k[2]-k[0])),cfg[Q(k[2]*(k[1]-k[0]),k[1]*(k[2]-k[0]))])]
    out={'published_five_calibrations':len(controls),'twelve_j_bounded_all_twists_a_le1024_to_10pow100':stats(ps),
         'eleven_nonoverlapping_classes_a_le1024_to_10pow100':stats(p),'shared_Campbell_class':stats(p0),
         'allheight_regular_models':sum(map(len,reg.values())),'regular_originals_only':all(tuple(z['abc']) in controls for v in reg.values() for z in v),
         'allheight_pairwise_coprime_10pow100':stats({k:extra[k] for k in all_cop}),
         'allheight_untranslated_double_positive_integrals':[],
         'allheight_translated_double_candidate_slots':shifted_checks,'translated_infinities_on_tested_slots':infinity,
         'allheight_translated_double_positive_integrals':shifted_hits,
         'allheight_at_most_one_shared_pair_to_32768':stats({k:xs for k,(r,xs) in singly.items()}),
         'max_singly_shared_smallest_slope':max(k[0] for k in singly),'max_singly_shared_largest_slope':max(k[2] for k in singly),
         'allheight_selected_deep_pell_10pow100':stats(extra),'independent_GMP_small_replays':len(gm),
         'distinct_coefficient_triples_all_domains':len(both),'twist_classification':classifications,
         'nontrivial_twists_with_a_positive_mark_in_deep_pell':marked_twists,
         'multi_mark_models_in_deep_projection':[{'abc':abc,'marks':marks} for abc,marks in (ps|extra).items() if len(marks)>=2],
         'six_hits':[{'abc':abc,'marks':marks} for abc,marks in (ps|extra).items() if len(marks)>=6]}
    print(json.dumps(out,indent=2))
if __name__=='__main__':main()
