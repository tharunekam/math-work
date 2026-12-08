# Completion of the 22 exceptional sibling intervals

Here Q=26626r−1 is the only sibling multiplier whose prime can be 1 modulo 4. The 22 candidate ranges merge to 18 disjoint intervals containing 45,912,083,500 indices. Of these, 22,936,292,629 were already covered by the verified native single-form calculation on 112,770,423,362 ≤ k ≤ 555,135,766,951. That computation checked the necessary power condition for every r whose size and small factors permit both r and 26626r−1 to be prime. Re-reading its 170 consecutive sector outputs recovers 60,064,551,729 actual modular tests and no hit.

For the other 22,975,790,871 indices, fourteen fresh modular products include every r = 13313+39936k. Each product has gcd one with the original 917-digit cofactor C. This part does not assume either symbolic prime is prime. The exact unions of the two certified sorts of interval cover the complete original 22, with no uncovered endpoint. Thus none of the exceptional sibling intervals can occur. Together with the separate 423 ordinary exclusions, all 445 sibling intervals at hypothetical five-repeat support 45 are now excluded.

Run `node replay-complete.cjs` to verify the earlier native sector identities, partition coverage, all gcds and all original endpoint inclusions. Add `--full` to recompute the fourteen new modular products from their exact block and tail parameters.
