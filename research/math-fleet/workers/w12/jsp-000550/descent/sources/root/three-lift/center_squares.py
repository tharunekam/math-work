"""Lift each unique *signed* direction to the actual center pair. Signs are independent at different primes."""
from pathlib import Path
import json,math
P=Path(__file__).resolve().parent;R=json.loads((P/'centers.json').read_text());mod=32*81;rows=[]
for p in R['ordinary_primes_forced_to_overlap_direction']:
 assert R['signed_post_sieve_counts'][str(p)]==1
 t=8*pow(7,-1,p)%p;z=-822*pow(343,-1,p)%p
 assert t!=2 and t**5%p!=2
 pairs={(x,t*x%p)for x in range(p)if ((t**5-2)*x**4-5*(t**3-2)*x**2+4*(t-2))%p==0 and (2*(t**5-2)*x*x-5*(t**3-2)-z)%p==0}
 assert pairs=={(7%p,8%p),(-7%p,-8%p)};rows.append([p,sorted(pairs)]);mod*=p
assert mod*3==R['divisor_of_7y_minus_8x']
print(json.dumps(dict(local_center_pairs=rows,simultaneous_modulus_for_x2_minus49_y2_minus64_and_gap2_minus1=mod,divisor_of_linear_gap=3*mod,common_global_sign_required=False,original_solved=False),indent=2))
