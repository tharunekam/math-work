"""Independently reconstruct the B251 lift costs and equality classes of finite cores."""
from fractions import Fraction
from hashlib import sha256
import json
from math import gcd, lcm, prod
from pathlib import Path
import struct
import sys

HERE = Path(__file__).resolve().parent
sys.dont_write_bytecode = True
sys.path.insert(0,str(HERE.parent))
import replay


def scalar_fib(n, q):
    a, b = 0, 1
    for bit in bin(n)[2:]:
        x, y = a*(2*b-a)%q, (a*a+b*b)%q
        a, b = (x,y) if bit == '0' else (y,(x+y)%q)
    return a


def factor(n):
    out = {}
    d = 2
    while d*d <= n:
        while n%d == 0:
            out[d] = out.get(d,0)+1
            n //= d
        d += 1
    if n > 1:
        out[n] = out.get(n,0)+1
    return out


def inspect(path):
    source = path.read_bytes()
    spec = json.loads(source)
    bound = spec['bound']
    assert bound == 251
    primes = replay.primes(bound)[1:]
    periods = {p:len(replay.sequence(p)) for p in primes}
    common = lcm(6,*periods.values())
    assert common == spec['period_lcm']
    gcd_target = gcd(common,48)
    strides = {}
    for ell,v in factor(common).items():
        e = min(v,factor(gcd_target).get(ell,0))
        if e < v:
            strides[ell] = common//(ell**(v-e))
    assert strides == {int(k):v for k,v in spec['steps'].items()}
    assert gcd(*strides.values()) == spec['step_gcd'] == 48
    assert sorted(strides) == sorted(x['ell'] for x in spec['blocks'])
    seen = {}
    mapping = []
    num_groups = num_costs = checked = 0
    slack = 1
    for block in spec['blocks']:
        ell, D = block['ell'],block['stride']
        assert D%6 == 0 and strides[ell] == D
        left = set(primes)
        local_slack = Fraction(1)
        for step in block['reduction']['steps']:
            group = set(step['removed'])
            assert group and len(group)==len(step['removed']) and group <= left
            left -= group
            multiple = lcm(6,*(periods[p] for p in left))
            costs = {p:replay.lift_cost(p,gcd(multiple,periods[p]),D%periods[p]) for p in group}
            total = sum(costs.values(),Fraction(0))
            assert costs == {int(p):Fraction(c) for p,c in step['costs'].items()}
            assert total == Fraction(step['sum']) and total < 1
            local_slack = min(local_slack,1-total)
            num_groups += 1
            num_costs += len(group)
        slack = min(slack,local_slack)
        core = sorted(left)
        assert core == block['reduction']['core']
        signature = tuple((p,D%periods[p]) for p in core)
        assert sorted(x['parity'] for x in block['parities']) == [0,1]
        row = {'ell':ell,'stride':D,'core_size':len(core),'least_group_slack':str(local_slack),'representatives':[]}
        for entry in block['parities']:
            n, par, seed, span = (entry[i] for i in ('pairs','parity','seed','span'))
            assert n == 16384 == spec['pairs_per_parity'] and entry['primes']==len(core) and entry['cover']==0
            key = (signature,par,seed,span,n)
            if key not in seen:
                pairs = replay.samples(par,n,seed,span)
                digest = sha256()
                digest.update(struct.pack('<II',n,len(core)))
                for p,d in signature:
                    masks = replay.column(p,d,par,n,seed,span)
                    assert len(masks)==p
                    digest.update(struct.pack('<I',p))
                    for mask in masks:
                        digest.update(mask.to_bytes((n+7)//8,'little'))
                seen[key] = {'ell':ell,'parity':par,'columns':signature,'input':entry,
                    'pair_stream_sha256':sha256(''.join(f'{s} {t}\n' for s,t in pairs).encode()).hexdigest(),
                    'bitmask_matrix_sha256':digest.hexdigest()}
            representative = seen[key]
            assert entry == representative['input']
            # At every core prime for every stride, check twelve published-index
            # rows independently with the unreduced large stride and fast doubling.
            indices = [0,1,2,3,7,16,31,251,1024,8191,8192,n-1]
            for p,d in signature:
                masks = replay.column(p,d,par,n,seed,span)
                for i in indices:
                    s,t = replay.samples(par,n,seed,span)[i]
                    assert s>=2 and t>=2 and (s%3 or t%3)
                    square = scalar_fib(t,p)**2
                    expected = {(scalar_fib(s+k*D,p)+square)%p for k in (0,1,2)}
                    actual = {r for r,m in enumerate(masks) if (m>>i)&1}
                    assert expected == actual
                    checked += 1
            row['representatives'].append([representative['ell'],par])
        mapping.append(row)
    assert len(seen)==spec['distinct_finite_searches']
    assert len({r['bitmask_matrix_sha256'] for r in seen.values()}) == len(seen)
    a,b=0,1
    for _ in range(gcd_target):
        a,b=b,a+b
    assert a == spec['fib_gcd'] and factor(a)=={int(k):v for k,v in spec['fib_gcd_factors'].items()}
    second = next(p for p in replay.primes(2*bound) if p>bound)
    largest = spec['previous_minimum_largest']
    assert largest == 2203 and largest in replay.primes(largest) and max(factor(a))<largest
    assert second==spec['minimum_second_prime']
    first23 = replay.primes(89)[1:]
    assert len(first23)==23 and 89<second<largest
    radical = prod(first23)*second*largest
    assert radical == spec['minimum_odd_radical_given_25_primes']
    return {'source_sha256':sha256(source).hexdigest(),'bound':bound,'odd_primes':len(primes),'period_lcm':common,
        'stride_count':len(strides),'gcd_of_strides':gcd_target,'fib_stride_gcd':a,'fib_factorization':factor(a),
        'rational_costs_reconstructed':num_costs,'groups_checked':num_groups,
        'unique_coset_convolutions':replay.lift_cost.cache_info().currsize,'least_strict_slack':str(slack),
        'finite_parity_stride_obligations':len(mapping)*2,'distinct_bitmask_matrices':len(seen),
        'unreduced_stride_fast_doubling_cross_checks':checked,'proposed_minimum_second_prime':second,
        'largest_prime_lower_bound_input':largest,'odd_radical_from_prime_bounds':radical,
        'representative_mapping':mapping,'representatives':list(seen.values())}


if __name__=='__main__':
    print(json.dumps(inspect(HERE.parents[1]/'b251.json'),indent=2))
