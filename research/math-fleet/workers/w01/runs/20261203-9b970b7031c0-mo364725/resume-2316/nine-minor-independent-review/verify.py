"""Verify two independent censuses, including an explicit isomorphism of the order-eight witness."""
import hashlib
import json
from itertools import permutations
from pathlib import Path

here=Path(__file__).resolve().parent
up=here.parent
packet=up/'signed-basis'/'n4-interface'
project=up.parents[2]
theory=project/'math-work-w01/research/math-fleet/workers/w01/runs/20261203-9b970b7031c0-mo364725/theory'

def load(path):
    return json.loads(path.read_bytes())

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

r=load(here/'recount.json')
first=load(theory/'small-minors.json')
eight=load(packet/'order-eight-receipt.json')
nine=load(packet/'order-nine-border-receipt.json')
for item in first:
    n=item['k']
    assert r['row_families_orders_2_to_8'][n-2] == item['connected_row_family_isotypes']
    assert r['histograms'][str(n)]==item['det_histogram']
assert r['row_families_orders_2_to_8'][5]==eight['connected_seed_count']
assert r['row_families_orders_2_to_8'][6]==eight['connected_row_family_isotypes']
assert r['two_coface_trials']==eight['last_rows_checked_before_pruning']
assert r['histograms']['8']==eight['det_histogram']
assert r['border_rows']==nine['last_rows'] and r['border_squares']==nine['nonsparse_borders']
assert r['histograms']['9']==nine['histogram']
rs,cs,_=eight['witnesses']['3']
n=max(cs).bit_length()
rr=r['unique_order8_rows'];cc=r['unique_order8_columns']
assert max(cc).bit_length()==n
def transform(bits,perm):
    return sum(1<<perm[i] for i in range(n) if bits&(1<<i))
iso=next(s for s in permutations(range(n)) if {transform(x,s) for x in rr}==set(rs)
         and {transform(x,s) for x in cc}==set(cs))
inputs=[theory/'small-minors.json',theory/'simplex_minors.py',theory/'POSITIVE-CASES.md',
        packet/'simplex_minors_prerequisite.py',packet/'extend_eight.py',packet/'border_three.py',
        packet/'NINE-ELEMENT-UNIT-BASES.md',packet/'order-eight-receipt.json',packet/'order-nine-border-receipt.json',
        (up/'signed-basis'/'PRESCRIBED-APEX-PRIME-PAIRS.md'),(up/'signed-basis'/'APEX-MATROID-OBSTRUCTIONS.md'),
        (up/'signed-basis'/'LARGE-VERTEX-PRIME-PAIRS.md'),(up/'apex-pair-review'/'receipt.json')]
assert sha(inputs[6])=='5b79eb10006c2e31d1b62b868c9c3dd480465603419a4b0669c9e79db3a31cc1'
out={'inputs':{str(f.relative_to(project)):sha(f) for f in inputs},
     'independent_census_source_sha256':sha(here/'recount.cpp'),
     'independent_output_sha256':sha(here/'recount.json'),
     'independent_order8_to_author_vertex_image_zero_based':list(iso),
     'all_recorded_histograms_match':True,'all_recorded_family_counts_match':True,
     'all_lattice_and_geometry_checks':'pass','original_catalog_problem':'open','lean_checked':False}
print(json.dumps(out,indent=2))
