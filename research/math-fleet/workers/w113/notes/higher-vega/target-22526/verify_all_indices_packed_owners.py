"""Finite verification for the rank-three ordered-column reduction of the physical price criterion."""
from collections import Counter
import json
from higher_critical_owner_patterns import bits, canonical, maximal_independent, price_sets
def verify():
 expected={(0,98),(0,148),(1,104),(1,133),(2,74),(2,145)}
 all_={}
 for d in range(3,31):
  G=canonical(d);K=3*d-1;S=(1<<len(G))-1
  ex=[];patt=0;whole=0
  for I in maximal_independent(G,S):
   pp,unpacked=price_sets(G,S,I);patt+=len({v for v in pp if min(v.bit_count(),(I^v).bit_count())>=2});whole+=1
   phase=tuple(sum(1<<c for c in range(3) if I>>(3*j+c)&1)for j in range(d-1));assert sum(q!=r for q,r in zip(phase,phase[1:]))<=2
   if not unpacked:continue
   f=[k for k in range(3)if (I&((1<<K)-1))==sum(1<<x for x in range(k,K,3))];assert len(f)==1
   pot=[y for y in bits(S^I)if min(I&G[y],I^(I&G[y]))in unpacked]
   assert pot;ex.append((f[0],I>>K))
   if d==30:
    # Some uniform undistinguished run has length >=7 and may be extended arbitrarily.
    y=pot[0];assert y>=K or y//3>=7 or d-2-y//3>=7
  assert set(ex)==expected and len(ex)==6 and whole==9*d+3
  all_[d]=dict(owners=whole,packed_owners=whole-len(ex),potential_nontrivial_outside_patterns=patt)
 return dict(finite_indices=all_,rank=3,maximum_relevant_length=7,at_most_four_unmarked_runs=True,
  maximum_reduced_index=30,exceptional_pairs=sorted(expected))
if __name__=='__main__':print(json.dumps(verify(),indent=2))
