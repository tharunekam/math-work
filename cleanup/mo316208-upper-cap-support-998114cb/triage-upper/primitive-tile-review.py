"""Exhaust finite signed midpoint rows of radius 12 and check small acyclic placements."""
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from itertools import combinations, product
from math import gcd, lcm
from pathlib import Path
import json

from physical_reductions import acyclic
from port_filter import fixed, fronts
from tile_scale_certificate import BASIC, QUARTET, multiply, norm, weighted_difference

ROOT = Path(__file__).resolve().parent
POWERS = [(1,0)]
for _ in range(7):
    POWERS.append(multiply(POWERS[-1],(0,1)))
SHAPES = {'K': (3,-4,-12), 'L': (3,-4,-6,12), 'M': (2,-3,-4,12)}


def fractional_sum(row):
    return sum((Fraction(1,j) for j in row), Fraction())


def primitive_catalog():
    den = lcm(*range(1,13))
    weights = [den//d for d in range(1,13)]
    all_zero = []
    # Direct signed enumeration. Keep first nonzero coefficient positive to quotient reversal.
    for signs in product((-1,0,1), repeat=12):
        if sum(s*w for s,w in zip(signs,weights)):
            continue
        row = tuple(s*d for d,s in enumerate(signs,1) if s)
        if row and row[0] > 0:
            assert fractional_sum(row) == 0
            all_zero.append(row)
    all_zero.sort(key=lambda r:(max(map(abs,r)),len(r),r))
    catalog = []
    for row in all_zero:
        signed_subsum = next((part for size in range(1,len(row)) for part in combinations(row,size)
                              if fractional_sum(part)==0), None)
        radius = max(map(abs,row))
        entry = dict(row=row, radius=radius, length=len(row), dilation_gcd=gcd(*row),
                     proper_signed_zero_subrow=signed_subsum, displacement=2*sum(row),
                     even_halfspan_count=sum(j%2==0 for j in row),
                     unit_gain=weighted_difference([-j for j in row],row,POWERS))
        catalog.append(entry)
    assert len([r for r in catalog if r['radius']==12 and r['dilation_gcd']==1
                and r['proper_signed_zero_subrow'] is None]) == 7
    return catalog


def placements(shape, outgoing, incoming, graph):
    result = []
    for p in range(max(outgoing | incoming)+1):
        for sign in (1,-1):
            arcs = [(p-sign*j,p+sign*j) for j in shape]
            if not all(a in outgoing and b in incoming for a,b in arcs):
                continue
            if not acyclic(graph+arcs):
                continue
            gain = weighted_difference([a for a,b in arcs],[b for a,b in arcs],POWERS)
            result.append(dict(p=p, sign=sign, arcs=arcs, gain=gain))
    return result


def matches(rows,target):
    return all(sum(r['gain'][j] for r in rows)%7==target[j] for j in range(2))


def width_control(C):
    (outgoing,incoming),front=fronts(C)
    pins = fixed(0)+QUARTET+BASIC
    graph = list(front.items())+pins+[(10,('e',0)),(('e',4),('s',4))]
    outgoing -= {a for a,b in pins} | {10}
    incoming -= {b for a,b in pins}
    target = weighted_difference(outgoing,incoming,POWERS)
    assert norm(target)==6 and acyclic(graph)
    menus = {name:placements(row,outgoing,incoming,graph) for name,row in SHAPES.items()}
    pair_results = {}
    for names in ('KK','KL','KM','LL','LM','MM'):
        first,second = names
        first_menu,second_menu = menus[first],menus[second]
        pairs=(combinations(first_menu,2) if first==second else product(first_menu,second_menu))
        count=0
        exemplar=None
        for r,t in pairs:
            if not matches((r,t),target) or not acyclic(graph+r['arcs']+t['arcs']):
                continue
            count+=1
            if exemplar is None:
                exemplar=[r,t]
        pair_results[names]=dict(count=count,first=exemplar)
    assert pair_results['KK']['count']==0 and pair_results['KM']['count']>0
    # A one-shape extension: three unit L or three unit M, with required parity defect.
    # Stop at one witness per shape; these counts are not an exhaustive triple search.
    triples={}
    for name in ('L','M'):
        by_gain={}
        for index,r in enumerate(menus[name]):
            by_gain.setdefault(r['gain'],[]).append((index,r))
        def one_triple():
            for j,t in enumerate(menus[name]):
                for r in menus[name][:j]:
                    required=tuple((target[k]-r['gain'][k]-t['gain'][k])%7 for k in (0,1))
                    for h,u in by_gain.get(required,[]):
                        if h>j and acyclic(graph+r['arcs']+t['arcs']+u['arcs']):
                            return [r,t,u]
            raise AssertionError('Missing local control')
        triples[name]=one_triple()
        assert matches(triples[name],target)
    return dict(C=C,original_core_shift=0,sink=10,quartet=QUARTET,unit_T=BASIC,target=target,
                locally_acyclic_counts={k:len(v) for k,v in menus.items()},
                pair_results=pair_results,one_shape_triples=triples)


def main():
    catalog=primitive_catalog()
    values=set(map(tuple,[multiply(v,(3,2)) for v in POWERS]))
    two_K={tuple((a+b)%7 for a,b in zip(x,y)) for x,y in product(values,repeat=2)}
    assert not ({(1,2),(5,2)} & two_K)
    return dict(denominator_lcm=lcm(*range(1,13)),ternary_assignments=3**12,catalog=catalog,
                primitive_indecomposable_by_radius=dict(Counter(r['radius'] for r in catalog
                if r['dilation_gcd']==1 and r['proper_signed_zero_subrow'] is None)),
                two_K_gain_set=sorted(two_K),controls=[width_control(c) for c in (214,218)],
                source_pins={n:sha256((ROOT/n).read_bytes()).hexdigest() for n in
                ['physical_reductions.py','port_filter.py','tile_scale_certificate.py','tile-scale-certificate.json']})


if __name__=='__main__':
    print(json.dumps(main(),sort_keys=True))
