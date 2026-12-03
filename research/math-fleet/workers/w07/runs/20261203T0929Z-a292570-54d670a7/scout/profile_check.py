"""Check all 1,024 five-edge transition profiles and seven bit-dilation stages."""
from itertools import permutations
from collections import Counter
from random import Random
import sys
sys.set_int_max_str_digits(20000)

orders = list(permutations(range(5)))
def order_mask(ci, co, start):
    bits=0
    for j,ds in enumerate(orders):
        c=start
        for d in ds:
            if ((ci>>d)&1)!=c:break
            c=(co>>d)&1
        else:bits|=1<<j
    return bits

def spread(p):
    return sum(1<<(128*j) for j in range(120) if (p>>j)&1)

def swar(p):
    x=p
    for g in [64,32,16,8,4,2,1]:
        mask=((1<<g)-1)*(((1<<16384)-1)//((1<<(128*g))-1))
        x=(x|(x<<(127*g)))&mask
    return x

p0=[order_mask(ci,co,0) for ci in range(32) for co in range(32)]
p1=[order_mask(ci,co,1) for ci in range(32) for co in range(32)]
distinct=set(p0)-{0}
assert all(spread(p)==swar(p) for p in set(p0+p1))
rng=Random(29257002)
assert all((lambda x:spread(x)==swar(x))(rng.getrandbits(120)) for _ in range(64))
print('profile_count',len(p0),'with_nonempty_low_mask',sum(p!=0 for p in p0),'different_nonempty_masks',len(distinct))
print('total_set_bits',sum(p.bit_count() for p in p0),'both_start_states_distinct_nonempty',len(set(p0+p1)-{0}))
print('set_size_histogram',sorted(Counter(p.bit_count() for p in p0).items()))
print('raw_120bit_decimal_payload_bytes',sum(len(str(v))+1 for v in p0))
print('unique_spreads_as_decimals_bytes',sum(len(str(spread(v)))+1 for v in distinct))
