"""Enumerate independent direct signed edges and exact doubled-pole payloads."""
import hashlib,json
from collections import Counter,defaultdict
from fractions import Fraction as Q
from math import lcm
from pathlib import Path
from paired_audit import context,group,acyclic
from reciprocal_obstruction import is_zero_function
from reconstruct_general import residues

def doubled_terms(edge):
    a,b=edge
    if min(a,b)>=0:return [(a+b,Q(1,b-a))]
    u,r,s=(a,-b,1) if b<0 else (b,-a,-1)
    return [(2*(u+r),Q(s,r)),(2*(u-r),Q(-s,r))]

def main():
    base,tail,oo,ii,_,out,inc,_=context();fixed=base+tail
    primary={u:group(u,1,True) for u in range(3,184,2)
             if all(a in out and b in inc and b!=143 for a,b in group(u,1,True)) and acyclic(fixed+group(u,1,True))}
    maps={}
    for mode in ('before_any_primary','individually_with_some_primary'):
        ss=defaultdict(list);ct=Counter();pool=[]
        forward=[(u,-r) for u in oo for r in range(4,39,2) if -r in inc]
        reverse=[(-r,v) for v in ii-{143} for r in range(2,39,2) if -r in out]
        hh=[(u,v) for u in oo for v in ii-{143} if u!=v]
        def port_compatible(edge,ps):
            a,b=edge
            return a not in [x for x,y in ps] and b not in [y for x,y in ps]
        for typ,choices in [('HH',hh),('forward',forward),('reverse',reverse)]:
            for e in choices:
                if not acyclic(fixed+[e]):continue
                if mode.startswith('individually') and not any(port_compatible(e,s) and acyclic(fixed+s+[e]) for s in primary.values()):continue
                ct[typ]+=1;pool.append(e)
                terms=doubled_terms(e)
                assert dict((Q(t,2),w/2) for t,w in terms)==residues([e])
                for t,w in terms:ss[t].append(w)
        max_count=max(len(v) for v in ss.values());max_abs=max(sum(map(abs,v)) for v in ss.values())
        assert max_abs<257 and all(lcm(*(w.denominator for w in row))%257 for row in ss.values())
        maps[mode]={'counts':ct,'nonempty_poles':len(ss),'min_max_actual_doubled_poles':[min(ss),max(ss)],'max_terms_one_pole':max_count,
                    'max_exact_normalized_absolute_sum':str(max_abs),'max_lcm_bitlength':max(lcm(*(w.denominator for w in a)).bit_length() for a in ss.values()),
                    'ordered_pool_sha256':hashlib.sha256(json.dumps(pool,separators=(',',':')).encode()).hexdigest()}
    summary={'C':181,'source':143,'mobile_high_sink':True,'mandatory_odd_F_centers':sorted(primary),'raw':maps,
       'factor':'All coefficients doubled: HH 1/(b-a) at a+b, F +1/r at 2(u+r), -1/r at 2(u-r), R reversed.',
       'coverage':'Independent actual single-edge cycle, endpoint degree checks, excluding primary-consumed forward low2. Actual joint selection requires simultaneous degree/acyclicity.',
       'CRT':'At each pole L=lcm term denominators; Q=257 is coprime to L and greater than the sum of absolute normalized weights, hence L and 257 modular zero imply exact zero.',
       'full_score':'#extraHH+q, where qF=qR=q<=13. Full score100 leaves one high sink and high source143.',
       'partial_mod4':'With fixed source143 and completed primary, sum optional (F_odd - R_odd) + omitted high odd OUT - omitted high odd IN = 0 modulo4. At an odd doubled pole t, odd(a)-odd(b) = -t*(b-a) mod4 and (b-a)^(-1) = b-a mod4.'}
    print(json.dumps(summary,indent=2))
if __name__=='__main__':main()
