"""Check rational duals and exhaust all logically possible threshold patterns on mask 22526."""
from fractions import Fraction as F
from functools import reduce
from hashlib import sha256
from math import lcm
from operator import and_, or_
from pathlib import Path
import json

HERE = Path(__file__).resolve().parent
H, C, OWNER = F(19,115), F(19,50), 668
PINS = {2:'37a88f5ae6fb3df2cda83e298dd022b130e9650cb7010e00ec2b6e4ff129f522',
        34:'caf49ddfa3fb3bf0de67cd1115ab88e00b1fb841b035e660ebb2f319cf3985c2'}

def read(name, pin=None):
    raw = (HERE/name).read_bytes()
    assert pin is None or sha256(raw).hexdigest()==pin
    return json.loads(raw)

def coeff(pairs, domain, probability=False):
    terms = {k:F(v) for k,v in pairs}
    assert len(pairs)==len(terms) and all(k in domain and v>0 for k,v in terms.items())
    assert not probability or sum(terms.values())==1
    return terms

def census(flag):
    cones = read(f'sharp-joins-{flag}.json',PINS[flag])
    V = cones['extremeRays']
    S = [sum(v) for v in V]
    assert cones['flag']==flag and cones['owner']==OWNER
    census = read('pentagon-census-envelope.json','96e5713a51b12e887045a189134fe7abed6a3de63ee1eee39e6929762897d284')
    candidates = [tuple(r['cyclic_classes']) for r in census if r['flag']==flag and F(r['best_class_floor'])>=H]
    masks = sorted(set().union(*candidates))
    masses = {g:[sum(x for i,x in enumerate(v) if (g >> i)&1) for v in V] for g in [OWNER,*masks]}
    count = 1 << len(masks)
    all_bits = (1 << count)-1
    high = {}
    for i,g in enumerate(masks):
        ones = (1 << (1<<i))-1
        high[g] = (ones << (1<<i))*(all_bits//((1<<(2<<i))-1))
    def weak(gs):
        return all_bits ^ reduce(or_,(high[g] for g in gs),0)
    def strong(gs):
        return reduce(and_,(high[g] for g in gs),all_bits)
    def disjunction(regions):
        return reduce(or_,(weak(r) for r in regions),0)
    logical = all_bits
    for g in masks:
        for k in masks:
            if g&k==g:
                logical &= ~(high[g] & ~high[k])
    def projected(raw):
        weights = coeff(raw,range(len(V)),True)
        return {g:sum(w*F(x[i],S[i]) for i,w in weights.items()) for g,x in masses.items()}
    comparisons = 0
    def everywhere(constant, terms):
        nonlocal comparisons
        # Homogenize once before checking the integer value on every original ray.
        D = lcm(F(constant).denominator,*(F(w).denominator for w,g in terms))
        weights = [(int(w*D),masses[g]) for w,g in terms]
        z = int(D*constant)
        assert min(z*s + sum(x*v[i] for x,v in weights) for i,s in enumerate(S))>=0
        comparisons += len(S)
    data = read('deficient-cell-duals.json')
    rows = [a for a in data['cells'] if a['flag']==flag]
    regions = set(tuple(a['cell']) for a in rows)
    assert len(regions)==len(rows)
    complement = reduce(and_,(all_bits ^ strong(c) for c in candidates),all_bits)
    assert not logical & (complement ^ disjunction(regions))
    verified_logic = logical
    for a in rows:
        R = tuple(a['cell'])
        optimum = F(a['minimax'])
        assert F(a['alpha_floor'])==C
        primal = projected(a['witness'])
        assert primal[OWNER]>=C and max(primal[g] for g in R)==optimum
        mix = coeff(a['dual'],R,True)
        slope = F(a['slope'])
        assert slope>=0
        everywhere(slope*C-optimum,[(-slope,OWNER),*((x,g) for g,x in mix.items())])
        if optimum>H:
            verified_logic &= ~weak(R)
            continue
        for g,intercept,slope0,beta,limit in a['implied']:
            b = coeff(beta,R)
            intercept,slope,limit = map(F,(intercept,slope0,limit))
            assert slope>=0 and limit==intercept+H*sum(b.values())-slope*C and limit<=H
            everywhere(intercept,[(-1,g),(-slope,OWNER),*((x,k) for k,x in b.items())])
            verified_logic &= ~(weak(R) & high[g])
    active = {tuple(x) for x in data['summary'][str(flag)]['regions']}
    assert active<=regions and not verified_logic & (disjunction(active)^disjunction(regions))
    stage1 = len(active)
    cover = read('minimal-complement-cover.json')
    union_steps = 0
    discarded = []
    for record in cover['eliminations']:
        if record['flag']!=flag:
            continue
        R = tuple(record['remove'])
        assert R in active
        active.remove(R)
        assert active==set(map(tuple,record['others']))
        excluded = 0
        for case in record['cases']:
            T = case['positive']
            y,b = coeff(case['positive_weights'],T,True),coeff(case['upper_multipliers'],R)
            slope,intercept,value = map(F,(case['alpha_multiplier'],case['intercept'],case['value']))
            assert slope>=0 and value==intercept+H*sum(b.values())-C*slope and value<=H
            everywhere(intercept,[(-slope,OWNER),*((x,g) for g,x in b.items()),*((-x,g) for g,x in y.items())])
            primal = projected(case['primal'])
            assert primal[OWNER]>=C and all(primal[g]<=H for g in R) and min(primal[g] for g in T)==value
            excluded |= strong(T)
            union_steps += 1
        assert not verified_logic & weak(R) & ~disjunction(active) & ~excluded
        discarded.append(R)
    final = cover['result'][str(flag)]
    assert active==set(map(tuple,final['retained']))
    assert active=={tuple(x['region']) for x in final['exclusive']}
    for rec in final['exclusive']:
        R = tuple(rec['region'])
        q = projected(rec['primal'])
        assert q[OWNER]>=C and all(q[g]<=H for g in R)
        assert min(q[g] for g in rec['positive'])==H+F(rec['margin'])>H
        assert all(any(q[g]>H for g in r) for r in active if r!=R)
    reflection = [6,5,4,3,2,1,0,9,8,7,10,11]
    def reflect(g):
        return sum(1<<reflection[i] for i in range(len(reflection)) if g & 1<<i)
    def orbit(row):
        return tuple(sorted(reflect(m) for m in row))
    if flag==34:
        assert reflect(flag)==flag and reflect(OWNER)==OWNER
        assert set(map(orbit,active))==active
        from verify_strict_joins import adjacent
        sites=cones['sites']
        assert all(adjacent(x,y)==adjacent(sites[reflection[i]],sites[reflection[j]])
                   for i,x in enumerate(sites) for j,y in enumerate(sites))
        assert {tuple(v) for v in V}=={tuple(v[i] for i in reflection) for v in V}
    return {'flag':flag,'original_rays':len(V),'eligible_pentagon_classes':len(candidates),
            'threshold_boolean_assignments':count,'arithmetic_ray_comparisons':comparisons,
            'distinct_initial_cells':len(regions),'after_single_inclusions':stage1,
            'union_omissions':len(discarded),'joint_certificates':union_steps,'irredundant_members':len(active),
            'symmetry_representatives':len({min(r,orbit(r)) for r in active}) if flag==34 else len(active),
            'all_exclusive_witnesses':len(final['exclusive'])}

if __name__=='__main__':
    print(json.dumps([census(flag) for flag in (2,34)],indent=2))
