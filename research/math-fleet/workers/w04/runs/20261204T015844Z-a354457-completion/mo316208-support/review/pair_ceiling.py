"""Elementary sharp pair bound for the C181 fixed-prefix high/low menu, k<=19."""

import hashlib
import json
from pathlib import Path

from paired_audit import context, eligible, group


def main():
    folder=Path(__file__).resolve().parent
    ctx=context();rows=eligible(ctx)
    outslots,inslots=ctx[5],ctx[6]
    forward={}; raw_centers={}
    for k in range(2,20):
        raw_centers[k]=[u for u in range(3*k,187-3*k)
                        if all(a in outslots and b in inslots and a!=131 and b!=143
                               for a,b in group(u,k,True))]
        forward[k]=[u for u in raw_centers[k] if (u,k,True) in rows]
    radii=[k for k,us in raw_centers.items() if us]
    assert len(radii)==13 and raw_centers[18]==[61] and raw_centers[19]==[58]
    assert (115,79) in group(61,18,True) and (115,77) in group(58,19,True)
    q12_raw=(folder/'C181-q12-geometry.json').read_bytes()
    q12=json.loads(q12_raw)
    assert q12['q']==12 and q12['exact_rational_zero'] and q12['infinite_tail_acyclic']
    assert len(set(k for u,k,f in q12['optional_arms'] if f))==12
    print(json.dumps({'k_scope':[1,19],'mandatory_f_k':1,'source':143,'sink':131,
          'individual_radius_by_degree_feasible_centers':raw_centers,
          'individual_radius_after_acyclicity':forward,
          'possible_forward_optional_radii':radii,'incompatible_forced_arcs':[[115,79],[115,77]],
          'sharp_max_pairs_in_degree_compatible_acyclic_zero_cost_gadgets':12,
          'q12_witness_receipt_sha256':hashlib.sha256(q12_raw).hexdigest(),
          'q12_score':q12['score'],'ordinary_HH_still_needed':100-q12['score'],
          'proof':'Only thirteen forward low radii can be chosen, each at most once. Radius 18 forces center 61 and edge 115 to 79; radius 19 forces center 58 and edge 115 to 77. Distinct edges cannot share source 115. The independent q12 receipt witnesses equality for the gadget geometry.'},indent=2))


if __name__=='__main__':main()
