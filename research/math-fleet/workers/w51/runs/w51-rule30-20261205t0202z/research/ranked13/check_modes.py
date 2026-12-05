"""Replay the collapsed modes and verify their no-remerging invariant."""
import json
from itertools import product

from check_mixture import SIZE, first_ten, image, bits
from make_gap_tables import allowed, ranks, EX, READ


def main():
    values=ranks()
    modes=[EX.get(x,0) for x in range(SIZE)]
    rel=[first_ten(x) for x in range(SIZE)]
    abstract=[]
    for q in range(4,26):
        if q>=7:
            observed={(modes[x],modes[y]) for x,row in enumerate(rel) for word,ends in row
                      for y in bits(ends) if values[x]==values[y]}
            expected={(m,n) for m,n in product(range(5),repeat=2) if allowed(q,m,n)}
            assert observed==expected
            for x,row in enumerate(rel):
                for word,ends in row:
                    for y in bits(ends):
                        if values[x]==values[y]:assert word==READ[modes[x]]
            abstract.append((q,sorted([list(z) for z in observed])))
        rel=[[(w,image(s,0)) for w,s in row] for row in rel]
    def ok(a,b):return a==b or tuple(sorted((a,b))) in ((1,3),(2,4),(3,4))
    for q,a,b,u,v in product(range(7,12),range(5),range(5),range(5),range(5)):
        if ok(a,b) and allowed(q,a,u) and allowed(q,b,v):
            assert ok(u,v)
            assert a==b or u!=v
    return {'mode_names':['ordinary','A','B','C','D'], 'masked_prefix_codes':list(READ),
            'first_ten_masks_match_rank_preserving_paths':True,
            'transitions_for_7_8_9_10_11':dict(abstract[:5]),
            'gaps_beyond_11_have_identical_abstract_transitions':
               all(a[1]==abstract[4][1] for a in abstract[4:]),
            'ordered_five_way_cases_checked':5**5, 'no_remerge':True}

if __name__=='__main__':print(json.dumps(main(),indent=2))
