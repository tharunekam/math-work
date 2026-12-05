"""Combine fully decided slices, checking inverse-base coverage exactly once."""
import argparse,json
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('verified',type=Path);p.add_argument('slices',type=Path);p.add_argument('indices',type=int,nargs='+');args=p.parse_args()
table=[];bases=set();direct=first=extra=checked=covered=positives=0
for i in sorted(args.indices):
    row=json.loads((args.verified/f'verified-{i}.json').read_text())
    select=json.loads((args.slices/f'degree46-slice-{i}'/'selection.json').read_text())
    base,inv=select['s'],select['inverse_base'];local={base,inv}
    assert select['index']==i and row['base']==base and bases.isdisjoint(local)
    retained=[r['torus'] for r in row['retained']]
    size=row['normalized_torus_classes']
    assert row['first_sieve_exclusions']+row['additional_six_input_exclusions']+len(retained)==size
    table.append(dict(index=i,base=base,inverse_base=inv,retained=retained));bases.update(local)
    direct+=size;first+=row['first_sieve_exclusions'];extra+=row['additional_six_input_exclusions']
    checked+=row['verified_original_input_values'];covered+=size*len(local);positives+=len(retained)*len(local)
result=dict(direct_slices=table,direct_classes=direct,first_sieve_exclusions=first,additional_six_input_exclusions=extra,verified_additional_input_values=checked,covered_bases=len(bases),covered_normalized_classes=covered,covered_four_uniform_orbits=positives,ambient_complete=False)
print(json.dumps(result,indent=2))
