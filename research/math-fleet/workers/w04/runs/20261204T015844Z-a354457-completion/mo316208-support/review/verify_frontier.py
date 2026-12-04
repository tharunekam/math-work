"""Independent fixed-pole obstructions and constructive solver smoke tests."""

import json
from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path

from reciprocal_obstruction import is_zero_function, source_data
from reconstruct_general import pole_subsets, reconstruct, residues, zero_packet_choices


def check():
    base,outs,ins = source_data()
    out = {}
    shift = lambda a: a+8 if a >= 0 else a
    shifted = [(shift(a),shift(b)) for a,b in base]
    assert is_zero_function(shifted)
    triple = [(4,-2),(7,5),(1,3)]
    assert is_zero_function(triple) and -2 not in {b for a,b in shifted}
    so = sorted(list(range(8))+[a+8 for a in outs])
    si = sorted(list(range(8))+[b+8 for b in ins])
    by_midpoint = defaultdict(list)
    for a in so:
        for b in si:
            if a != b:
                by_midpoint[a+b].append((a,b))
    neutral = []
    for es in by_midpoint.values():
        for k in range(1,len(es)+1):
            for subset in combinations(es,k):
                if any((b,a) in subset for a,b in subset):
                    continue
                if sum(Q(1,b-a) for a,b in subset) == 0:
                    neutral.append(subset)
    assert not neutral
    out['C85'] = {'free_out':so,'free_in':si,'rational_translation_valid':True,
                  'neutral_triple':triple,'free_midpoint_group_count':len(neutral)}

    p = Path(__file__).resolve().parents[1]/'search'
    pattern_files = [p/'three-release-shards/shard-08.jsonl',
                     *sorted((p/'endpoints').glob('row9-3release-mixed-*.jsonl'))]
    samples = []
    for path in pattern_files:
        for line in path.read_text().splitlines():
            row = json.loads(line)
            if row.get('kind') != 'moment_survivor':
                continue
            dropped = {tuple(e) for e in row['release']}
            known = [e for e in base if e not in dropped]+[tuple(e) for e in row['hh']]
            centers = [(a,1) for a in row['forward']]+[(b,-1) for b in row['reverse']]
            target = {p:-v for p,v in residues(known).items()}
            options = [(str(p),str(target[p]),len(pole_subsets(centers,Q(p),target[p],None)))
                       for p in sorted(target)]
            solutions = list(reconstruct(known,centers))
            assert not solutions and any(k==0 for _,_,k in options)
            samples.append({'source':row['source'],'sink':row['sink'],'pole_counts':options,
                            'assignments':len(solutions)})
    out['raw_survivor_checks'] = samples
    known = [(104,78),(26,52),(66,56),(36,46),(151,165),(137,123)]
    fixture = list(reconstruct(known,[(65,1),(51,1),(144,-1)]))
    assert fixture == [[(65,-26),(51,-10),(-14,144)]]
    out['positive_radius_fixture'] = fixture
    zero_centers = [(3,1),(9,1),(6,1),(2,-1),(6,-1),(10,-1)]
    zero_maxima = list(zero_packet_choices(zero_centers,None))
    assert (((((9,1),3),((6,1),6),((10,-1),2))),11) in zero_maxima
    out['zero_target_maximum_group_fixture'] = zero_maxima
    print(json.dumps(out,indent=2))


if __name__ == '__main__':
    check()
