# Sharper cell cap bound from the quadratic character

Conditional residual (beta,gamma)=(0,0) elementary-nine model for (2187,3,27). Builds on INVARIANT-FIBER-PACKING.md (dbdbc4231ee61b11689d1362f8378bbee0079830) and the chart-profile theorem. The previously published independent Python census is at 7d335e1798f3e4717ea44233b42b7f82495d9990, with exact local Git blob 19844a63bed67c021b63eb57d564f5339118376e.

An exterior short orbit in chart t with labels (c,d) consists of
    (c-u²/t,d,u,t), u in F9.
Two distinct selected orbits in one cell (same t and d) with labels c1,c2 must have quadratic character chi(c2-c1)=-chi(t). Indeed if the character were chi(t), there would be nonzero u with c2-c1=-u²/t, since -1 is square in F9. Take the two points of the first orbit with u and -u, and the point of the second orbit with u=0. Their sum is zero over F3, as its h coordinate is -c1+u²/t+c2. These are three distinct collinear projective shorts, impossible. Also a difference c2-c1 on the projective direction of a short q in J is impossible, because the two points at u=0 then lie on a projective line with q.

There are exactly two projective directions of each character in F9*/{+/-1}. Any three points of an affine F3-plane whose pair differences lie in only two directions must be collinear: a noncollinear triangle has three distinct directions of sides. But three collinear c labels in a cell give collinear short points at u=0. Hence every cell has at most two selected short orbits, regardless of its chart. When Q intersect J has two shorts of the large-chart character, both directions of that character are prohibited. In a small chart the required difference character would be precisely that prohibited character. Thus a small-chart cell has at most one selected short orbit.

In the W_J=15 case of the fiber-packing theorem, Q intersect J has two shorts and both have the large-chart character by the chart theorem. Re-run the exact census with its upper bound hi replaced by min(hi,2) in a large chart, min(hi,1) in a small chart. The independent Python and JavaScript enumerations both give:
    raw 27216
    weights 7380
    packing 11592
    active 5616
Thus an additional 648 labeled tuples are eliminated beyond the previous 6264, and 105084 of the 110700 weight-feasible colored tuples are now excluded. For the case j=0 (all four free J-host orbits through q', the non-stabilized short), the remaining counts are 0,0,144,144 for special charts 0,1,2,3 respectively. In particular that case forces the sole free rank-one host orbit to occur in a small chart.

Exact local Python replay: take verify-invariant-fiber-packing.py at 7d335e1798f3e4717ea44233b42b7f82495d9990, insert the line
       hi=min(hi,2 if t<2 else 1)
immediately before the unique line "       if lo>hi:break", and change the final expected active count from 6264 to 5616. The resulting local script Git blob is 060933b7e1fd68852354c7ef5734f9528c553a7a; exit zero. For the independent JavaScript replay replace the expression assigned to hi with Math.min(t<2?2:1,v&&w?3:(m+3-Math.max(v,w))), and change the expected active count to 5616. Both algorithms reproduced the same counts by special chart and j. No unrestricted root proof, Lean kernel acceptance, or complete exclusion of W_J=15 is asserted.
