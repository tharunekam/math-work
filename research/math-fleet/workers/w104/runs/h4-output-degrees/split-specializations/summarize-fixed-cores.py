"""Merge the prespecified two ranges and report concrete six-root cutoff by odd core."""
import csv,json,math
from pathlib import Path
ROOT=Path(__file__).resolve().parent
rows=json.loads((ROOT/'partial-root-bounds-255.json').read_text())+json.loads((ROOT/'fixed-cores-257-1023.json').read_text())
assert [x['d'] for x in rows]==[d for d in range(7,1024,2) if d%3]
with (ROOT/'fixed-core-cutoffs.csv').open('w',newline='') as f:
    w=csv.writer(f,lineterminator='\n');w.writerow(['odd_core','even_lower_eventual','constant_degree_divisor','six_root_even_cutoff'])
    for x in rows:
        d=x['d'];T=d-3
        m=2*(2*T*T*(T-2)+8).bit_length() if x['even_lower']>=6 else None
        w.writerow([d,x['even_lower'],x['bound'],m])
cores=sorted([5]+[x['d'] for x in rows if x['even_lower']<6])
def odd_core(d):return d//(d&-d)
exps=[d for d in range(1,1024) if odd_core(d) in cores]
result=dict(checked_odd_cores=len(rows),six_root_odd_cores=sum(x['even_lower']>=6 for x in rows),
            full_uniformity_eventual_odd_cores_certified=sum(x['even_lower']==x['d']-1 for x in rows),
            infinite_even_four_uniform_permutation_odd_cores=cores,positive_bounded_exponents=exps,
            count_eligible_bounded_exponents=sum(bool(d%3) for d in range(1,1024)),
            count_infinite_even_four_uniform_permutation_exponents=len(exps),
            per_core_six_root_threshold='T=d−3; 2*bit_length(2*T*T*(T−2)+8)',
            uniform_six_root_even_cutoff=62)
(ROOT/'fixed-core-summary.json').write_text(json.dumps(result,indent=2,ensure_ascii=False)+'\n')
print(json.dumps(result,ensure_ascii=False))
