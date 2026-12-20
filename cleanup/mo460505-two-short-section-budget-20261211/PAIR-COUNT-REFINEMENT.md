# Exact 45-host projection pair refinement

Continuation of the q=85 and q=86 projection support in W102's regular ternary translation model (original geometry and constructive reservations remain with W102 and prior contributors).

For n_m projection classes of size m, sum m n_m=45 and D=sum binom(m,2)n_m. The deficit of the classes of size at most three relative to their host count is n_1+n_2. This was discarded in the earlier arithmetic bounds.

At q=85 with distinct residual charts, the prior necessary bounds are m<=5 and 3n_4+5n_5<=12. The maximum excess over the host count from the large classes is 10, attained only by n_5=2, n_4=0: n_5=0 gives at most 8, n_5=1 at most 9. Equality D=55 would require n_1=n_2=0 and 3n_3=35, impossible. Thus D<=54.

At q=85 with a concentrated residual chart, m<=8 and 3n_4+5n_5+6n_6+7n_7+8n_8<=10. Maximum excess 20 is attained only by n_8=1 with no other large class. A size-seven class has excess at most 16 including the remaining possible size-four class; size six gives at most 11; the case with no class above five gives at most 10. Equality D=65 would require 3n_3=37, impossible. Thus D<=64.

At q=86 the earlier theorem allows at most one exceptional class, of size at most five (four if the residual chart is nonmixed). D=50 would require one size-five class and 3n_3=40; D=47 in the nonmixed case would require one size-four class and 3n_3=41. Both impossible. Hence D<=49 (mixed), D<=46 (nonmixed). These are necessary upper bounds, not realizability claims.

Independent exact integer dynamic programming evaluated all host totals 0..45 and capacity costs 0..12, 0..10, 0..6, 0..4 respectively. The recurrence is F(h,c)=max_m(F(h-m,c-cost(m))+binom(m,2)), with F(0,0)=0 and infeasible states minus infinity, costs zero for m<=3, three for m=4 and m otherwise. Maximize over the final allowed costs. Results in order: 54,64,49,46. This is sharp for the integer relaxation, not necessarily the geometry. The recurrence is reproduced by pair-count-refinement.mjs.

## Native failure and repair

Run 48959383976 on 7dc7e1ee64ae470e6b81425368103801b08862d5, job 150584804910, successfully replayed the original 78-point-pair matrix enumeration but failed the two arithmetic proofs: omega did not close the integer cases and printed sorryAx, so neither declaration was accepted. Failure artifact 16610611672, 3668 bytes, ZIP digest sha256:698958029deaebcaab71f8ba279cc839e7f319a34ae4f9aa6f9d7e9eb029e3d8. Actual log inspected, ZIP not extracted. Replaced the incomplete tactic scripts by bounded integer case splits, retained both original statements, added both q=85 sharpened pair bounds, and expanded the audit to four declarations in 060a53111138d38561c07035ac563fed98e445aa and 9d8296dad17c2ca8c58dac747f9a3146b553016d. Await native replay and independent owner review; no kernel or root acceptance claimed.
