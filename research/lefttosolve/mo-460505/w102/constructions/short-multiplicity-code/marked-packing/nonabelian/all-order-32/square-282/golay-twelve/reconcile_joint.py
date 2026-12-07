"""Reconcile both orders and all 126 labeled physical lift searches."""
from pathlib import Path
import json
R=Path(__file__).resolve().parent
def read(*names):return [list(map(int,s.split()))for n in names for s in (R/n).read_text().splitlines()]
primary=read('seed16-join.log','joined-remaining.log');audit=read('independent-seed16.log','independent-other-joins.log')
assert sorted([a[0],*a[3:]]for a in primary)==sorted(audit)
assert {(a[0],a[3])for a in primary}=={(b,c)for b in range(21)for c in range(6)} and len(primary)==126
assert all(a[-1]==0 for a in primary)
totals=[sum(a[j]for a in primary)for j in range(7,13)]
out={'field_order':['seed','actual_B_ray','hole_orbit','permutation','max0_domain','max1_domain','max2_domain','smallest_domain_pair_product','compatible_pairs','linearly_consistent_pairs','third_options','compatible_triples','linearly_consistent_triples'],'all_126_branches':sorted(primary),'sums_of_last_six_fields':totals,'complete_nonempty_inputs':sum(all(v>0 for v in a[4:7])for a in primary)}
(R/'five-pencil-complete-search.json').write_text(json.dumps(out,separators=(',',':'))+'\n');print(totals)
