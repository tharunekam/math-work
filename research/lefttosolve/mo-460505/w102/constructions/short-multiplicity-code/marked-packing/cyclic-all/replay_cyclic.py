"""Check coverage without using cyclic distances, then replay each coordinate proof."""
from collections import Counter, defaultdict
from itertools import combinations
from pathlib import Path
import hashlib
import json

N = 32
all_quads = set(combinations(range(N),4))
orbits = {}
classes = Counter()
while all_quads:
    block = next(iter(all_quads))
    family = {tuple(sorted((q+t) % N for q in block)) for t in range(N)}
    assert family <= all_quads
    all_quads.difference_update(family)
    pairs = [p for f in family for p in combinations(f,2)]
    linear = len(pairs)==len(set(pairs))
    classes[len(family),linear] += 1
    if linear:
        orbits[min(family)] = (family, set(pairs))
short_orbits = [a for a in orbits if len(orbits[a][0])<32]
assert short_orbits == [(0,8,16,24)]
short = short_orbits[0]
eligible = sorted(a for a, (_,p) in orbits.items() if p.isdisjoint(orbits[short][1]))
expected = {(a,b) for a,b in combinations(eligible,2) if orbits[a][1].isdisjoint(orbits[b][1])}

file = Path(__file__).with_name('regular-cyclic-32-certificates.json')
evidence = json.loads(file.read_bytes())
assert evidence['full_bases_eligible_with_short_orbit']==len(eligible)
seen = set()
results = Counter()
min_seeds = Counter()
seeds = set()
nsteps = 0
for row in evidence['packings']:
    a,b = (tuple(s) for s in row['full_bases'])
    assert (a,b) in expected and (a,b) not in seen
    seen.add((a,b))
    planes = sorted(orbits[short][0]|orbits[a][0]|orbits[b][0])
    assert len(planes)==72
    cert = row['span']
    assert cert and len(cert['seed']) <= 6
    seed=set(cert['seed'])
    assert len(seed)==len(cert['seed']) and seed<=set(range(N))
    reached = set(seed)
    for idx, new in cert['steps']:
        assert set(planes[idx])-reached=={new}
        reached.add(new)
    enclosed = sum(set(f) <= reached for f in planes)
    assert enclosed == cert['whole_blocks'] and len(reached)==cert['closure_size']
    assert enclosed==evidence['classes'][row['class_id']]['six_seed_max_blocks']
    assert enclosed >= 41 or enclosed < 18
    results[(len(reached),enclosed)] += 1
    nsteps += len(cert['steps'])
    seeds.add(tuple(cert['seed']))
    min_seeds[len(seed)]+=1
assert seen==expected
summary={'independent_enumeration':'all 35,960 four-subsets removed by translation orbits; all pair-disjointness tested as literal unordered marked pairs',
         'orbits_by_length_and_intrinsic_linear':{str(k):v for k,v in sorted(classes.items())},
         'eligible_full_orbits_with_cosets':len(eligible),'eligible_pairs':len(expected),
         'certified_by_closure_and_blocks':{str(k):v for k,v in sorted(results.items())},
         'explicit_quadrangle_steps_replayed':nsteps,'distinct_seeds_used':len(seeds),
         'tested_six_seeds':dict(min_seeds),'certificate_sha256':hashlib.sha256(file.read_bytes()).hexdigest()}
print(json.dumps(summary,indent=2))
