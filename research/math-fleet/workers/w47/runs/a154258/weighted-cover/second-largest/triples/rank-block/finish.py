"""Join B500 triple strides, finite rank cases, and the 11-adic terminal lift."""
from fractions import Fraction
import hashlib
import json
from math import gcd,lcm,prod
from pathlib import Path
import sys
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent))
from plan import period,primes


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    stride_file=here/'stride55440.json'
    conditional_file=here/'b500-g5040.json'
    strides=json.loads(stride_file.read_text())
    conditional=json.loads(conditional_file.read_text())
    records=strides['blocks']
    assert strides['bound']==conditional['bound']==500
    assert gcd(*(block['stride'] for block in records))==55440==11*5040
    assert len(records)==29 and all(len(b['parities'])==2 for b in records)
    assert all(p['cover']==0 for b in records for p in b['parities'])
    assert conditional['rank_divides']==5040 and conditional['assumed_prime_exceeds']==2200
    assert all(test[k]['cover']==0 for test in conditional['searches'] for k in ('short_rank','large_rank'))
    ordinary=conditional['ordinary_reduction']
    odd_primes=primes(500)[1:]
    flattened=[p for step in ordinary['steps'] for p in step['removed']]+ordinary['core']
    assert sorted(flattened)==odd_primes
    outside=set(odd_primes)-set(ordinary['steps'][0]['removed'])
    H=lcm(6,*(period(p) for p in outside))
    assert H%6==0 and H%11!=0
    final=ordinary['steps'][0]
    ordinary_cost=sum(Fraction(x) for x in final['costs'].values())
    assert ordinary_cost==Fraction(final['sum'])==Fraction(67,121)
    cost=ordinary_cost+Fraction(2,11)
    assert cost<1
    p=primes(2300)[1:]
    minimum_second=next(q for q in p if q>500)
    minimum_largest=next(q for q in p if q>2200)
    lowest=p[:23]+[minimum_second,minimum_largest]
    assert len(lowest)==25 and sorted(set(lowest))==lowest
    out={'base_bound':500,'base_odd_prime_count':len(odd_primes),'stride_gcd':55440,'stride_count':len(records),
        'parity_obligations':2*len(records),'distinct_finite_searches':strides['distinct_core_searches'],
        'maximum_stride_search_nodes':max(p['nodes'] for b in records for p in b['parities']),
        'finite_rank_divisor':5040,'short_rank_candidates':conditional['catalog_size'],
        'remaining_rank_multiple':11,'final_restored_small_primes':final['removed'],'outside_period_lcm':H,
        'outside_lcm_mod_11':H%11,'ordinary_group_cost':str(ordinary_cost),'extra_prime_cost_upper':'2/11',
        'total_cost_upper':str(cost),'strict_slack':str(1-cost),'minimum_second_prime':minimum_second,
        'external_largest_prime_lower_bound':minimum_largest,'external_distinct_odd_count':25,
        'minimizing_odd_factors':lowest,'minimum_odd_radical':prod(lowest),
        'stride_receipt_sha256':digest(stride_file),'restricted_rank_receipt_sha256':digest(conditional_file)}
    print(json.dumps(out,indent=2))


if __name__=='__main__':
    main()
