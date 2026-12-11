# Additive-subgroup label matching without an invariance restriction

Generation 43, disjoint W9061569/W103 forbidden-order support. Retains the classical affine polarity graph, ODD-FIELD-POLARITY-SURGERY.md, PARTIAL-DEGREE-SURGERY.md, and SQUARE-SUBFIELD-SATURATION.md. The improvement removes the earlier w-invariance condition; it does not prove the root or H2.

## Exact additive matching lemma

Let F be any finite field of odd order Q with w²-w+1=0, and H any additive subgroup of F. Define a label b≠0 to be bad if -b² belongs to H. Every good label can be paired with another good label c satisfying b²+c²=bc, and all such pairs may be chosen disjoint.

In characteristic 3, w=-1 and every two-cycle is either all good or all bad, since signs have the same square. Otherwise w has order six. Each orbit (b,wb,w²b,-b,-wb,-w²b) has three opposite label pairs, each uniformly good or bad. Put x=-b², y=-(wb)², z=-(w²b)². The root identity gives 1+w²+w⁴=0, hence x+y+z=0. If any two of x,y,z belong to H then the third belongs to H by additive closure and negation. There cannot be exactly two bad opposite pairs. With zero bad opposite pairs, pair consecutive labels. With three bad pairs no good labels remain. With exactly one bad opposite pair, rotate so that indices 0 and 3 are bad; the remaining edges (1,2) and (4,5) are adjacent pairs of good labels. For adjacent labels c=wb the root equation gives b²+c²=bc. This exhausts the good labels; no invariance under w or w² is needed.

Consequently the exact number of usable labels (for the whole H) is
  K(H)=Q-1-2|H ∩ {-b² : b≠0}|.
The map b↦-b² is two-to-one because the field is odd. Write chi for the quadratic character with chi(0)=0 and A(H)=sum over H of chi. Then K(H)=Q-|H|-chi(-1) A(H), an even integer. For every even 2≤k≤K(H) and every r from 0 to |H| choose a symmetric D⊆H of size r (zero and opposite pairs). Since D+D⊆H, choose k/2 of the disjoint good-label pairs for H and apply the previously established polarity repair theorem. This produces simple k-regular C4-free graphs of every order (k+1)Q-r. This is exact as a label capacity for H itself, not necessarily for its proper subsets D.

## Unconditional square-field extension

Let s=p^m be any odd prime power, Q=s², E=F_s⊂F_Q. For *every* additive U⊂E of cardinality u=p^d, 0≤d≤m, choose v outside E, H₀=E+vU, and a nonsquare alpha. The previous square-subfield line-character argument (which never needed w-invariance) gives A(H₀)=s-u and A(alpha H₀)=-(s-u). Thus the new exact matching lemma gives K(alpha H₀)=(s+1)(s-u). The root w exists in F_Q, including when it is outside E. For all even 2≤k≤(s+1)(s-u), the attainable interval is
  [(k+1)Q-su, (k+1)Q].
At k=(s+1)(s-u)>0 this is sharp within the specified surgery by the earlier spectral bound, without any invariance hypothesis. The u=1 interval was already known. The new part is non-invariant U with u>1, including characteristic p≡5 mod 6. Example s=25, Q=625, u=5, k=520: all 126 orders from 325500 to 325625 are attainable. The large example is checked at label/field level; actual repaired graph regression uses small k.

More generally, for any additive H of cardinality h≥s, the same spectral estimate for its indicator gives
  A(H)≥-s+h/s.
Indeed sum_{x,y∈H}chi(x-y)=h A(H), and the lower spectral bound is -s(h-h²/Q). Thus K(H)≤Q-h+s-h/s. Every possible additive cardinality h≥s is h=su with u a p-power; the alpha(E+vU) construction achieves this bound. For h≤s, K(H)≤Q-1, attained by any additive subgroup of the nonsquare line alpha E of that cardinality. This completely optimizes the usable label capacity over additive subgroups of each possible cardinality in every odd square field. In particular all the discrete positive-degree equality capacities from the prior spectral rigidity theorem are now achieved; no claim that every equality subgroup has the displayed shape.

## Regression and limitations

additive-subgroup-matching_audit.mjs adapts the previous exact field/graph regression; it checks both square and nonsquare scales with actual mixed-orbit matching, every distinct pair equation, exact cardinality and explicit graph degrees/codegrees. Executed the exact function body: 10 fields, 27 subgroup profiles, 6 non-invariant profiles including 3 new positive-degree profiles with u>1; 150912 label checks, 27264 orbits, 3338 mixed orbits; 33 graphs including 11 non-invariant graph cases, 49117 degrees and 736755 wedges. All assertions passed. General proof is independent of finite tests. The graph-level theorem still needs full Lean assembly and independent owner review. This is not a restriction on arbitrary graph orders or a solution of H2.
