#!/usr/bin/env python3
"""Identify the earlier six-mark escape as a q=5 Singer-family ruler."""
import json
from verify_singer_polarity_exact import difference_lookup

source=(0,1,3,8,12,18)
target=(0,4,6,9,16,17)
v=31
difference_lookup(source,v)
lookup=difference_lookup(target,v)
assert tuple(sorted(16*x%v for x in source))==target
gaps=tuple(b-a for a,b in zip(target,target[1:]))+(v+target[0]-target[-1],)
assert gaps==(4,2,3,7,1,14)
assert max(gaps)==gaps[-1]==14
assert v-max(gaps)==target[-1]-target[0]==17
print(json.dumps({'status':'PASS','arithmetic':'exact integers only',
                  'q5_parent':source,'affine_unit_modulo_31':16,'affine_translation':0,
                  'identified_target':target,'cyclic_modulus':v,'cyclic_gaps':gaps,
                  'largest_gap_of_this_target':14,'cut_span':17,
                  'ordered_difference_certificate':[
                      {'residue':d,'positive_mark':lookup[d][0],'negative_mark':lookup[d][1]}
                      for d in range(1,v)],
                  'scope':'Finite provenance for the target in singer73-certificate.md: a cut of a different Singer order, q=5.',
                  'limitation':'No new dense Sidon family or uniform cross-order compression theorem is claimed.'},indent=2))
