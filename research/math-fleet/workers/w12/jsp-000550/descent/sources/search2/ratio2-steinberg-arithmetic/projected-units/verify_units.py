"""Certify the projected S-units from exact norm divisors and two split probes."""
from collections import Counter, defaultdict
from functools import reduce
from math import gcd
from operator import xor
from pathlib import Path
import json
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
from verify import action_table, project, mask_basis


def read(path):
    return [json.loads(s) for s in path.read_text().splitlines()]


def nullrelations(columns):
    pivots={}
    kernel=[]
    for i,value in enumerate(columns):
        combination=1<<i
        while value and value.bit_length() in pivots:
            val,comb=pivots[value.bit_length()]
            value^=val
            combination^=comb
        if value:pivots[value.bit_length()]=(value,combination)
        else:kernel.append(combination)
    return len(pivots),kernel


def main():
    elements=read(HERE/'principals.jsonl')
    divisors=read(HERE/'divisor_rows.jsonl')
    n=len(elements)
    columns=[0]*n
    norm_factors=[Counter() for _ in elements]
    primitive=defaultdict(list)
    for pos,(p,j,f,entries) in enumerate(divisors):
        assert f>=1 and p not in (2,3,5,509) and entries
        assert sorted(entries)==entries and len({i for i,h in entries})==len(entries)
        scale=gcd(*(h for i,h in entries))
        key=tuple((i,h//scale) for i,h in entries)
        primitive[key].append([p,j,f,scale])
        for i,h in entries:
            assert 0<=i<n and h>0
            norm_factors[i][p]+=f*h
            if h%2:columns[i]|=1<<pos
    assert len({(p,j) for p,j,f,ent in divisors})==len(divisors)
    for (coords,norm,factors),exponents in zip(elements,norm_factors):
        assert len(coords)==36 and norm>0 and dict(factors)==exponents
        for p in (2,3,5,509):
            while norm%p==0:norm//=p
        for p,h in factors:
            norm,rem=divmod(norm,p**h)
            assert not rem
        assert norm==1
    rank,kernel=nullrelations(columns)
    assert rank==len(primitive)==570 and len(kernel)==19
    proj=action_table()[0]
    probes=[(q,table) for q,table in read(HERE.parent/'split.jsonl') if q in (22717,25873)]
    assert len(probes)==2
    char=[]
    for coords,_,_ in elements:
        tags=[]
        for q,tab in probes:
            vals=[sum(a*b for a,b in zip(coords,row))%q for row in tab]
            assert 0 not in vals
            bits=sum((pow(v,(q-1)//2,q)==q-1)<<i for i,v in enumerate(vals))
            tags.append(project(bits,proj))
        char.append(tags[0]|(tags[1]<<36))
    outputs=[]
    for mask in kernel:
        idx=[i for i in range(n) if mask>>i&1]
        assert reduce(xor,(columns[i] for i in idx),0)==0
        tags=reduce(xor,(char[i] for i in idx),0)
        outputs.append([hex(mask),tags%2**36,tags>>36])
    mixed=[r[1]|(r[2]<<36) for r in outputs]
    assert len(mask_basis(mixed))==19
    repeats=[v for v in primitive.values() if len(v)>1]
    return {'inputs':n,'prime_ideals':len(divisors),'rational_primes':len({r[0] for r in divisors}),
            'proportional_rows':repeats,'rational_rank_upper':len(primitive),'binary_rank':rank,
            'kernel_dimension':len(kernel),'projected_character_rank':len(mask_basis(mixed)),
            'kernel_hex_and_projected_characters_22717_25873':outputs}


if __name__=='__main__':
    print(json.dumps(main(),indent=2,sort_keys=True))
