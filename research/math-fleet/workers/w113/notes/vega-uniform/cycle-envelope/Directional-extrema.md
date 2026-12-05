# Worst and best five-cycle directions at a fixed interpolation parameter

The membership certificate for the original 43 affine guards is independently pinned at 1d4dc2135d8a2d7c40d8e4447b23e423bdf4119a. Joining its masks to the 66 exact minimum-energy functions at 18bf1c2ddeae1ef91d2b2fada648747b70600d0a gives 17 admissible two-piece directions, one single-polynomial direction (mask 1264), and two three-piece directions (3248 and 7312). Each family is represented both in the strict registered cell for t>0 and among all 66 induced cycles. The table in guard-and-orbit-join.json gives every automorphism orbit, its members, its admitted members, and its exact energy law. Every admitted ray has maximum independent-set mass 2/5−t/65.

For fixed t the single polynomial H is the largest of the three attainable minima, and the three-piece function L is the smallest. Write D for the two-piece law. In the following factorizations all differences are multiplied by 16900.

- H−D equals t(130−80t) up to 13/18, then (1−t)(338−208t).
- D−L equals 260t(1−t) up to 13/28, then 26(13−18t)(1−t) up to 13/18, then zero.

Each factor is nonnegative on the associated closed interval. Both inequalities are strict throughout 0<t<13/18. D and L coincide for the rest of the ray. Completing the square gives H(t)=15/992+(248/16900)(t−143/248)². Thus the parameter that minimizes the worst of all 66 directional optima, or the worst of the 20 admissible directional optima, is uniquely 143/248, with worst cost 15/992. The smallest cost at any parameter on any of the 20 admissible rays is 1/112, attained at 13/28 in the two three-piece directions. At t=0 all rays have cost 1/50 and at t=1 they meet at the uniform cost 3/169. The elementary real inequalities are also recorded in CycleProfileOrder.lean for native verification.
