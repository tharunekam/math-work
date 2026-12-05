# One-anchor construction from projective coordinates

Choose three source rows P,Q,R from the four affine-linear branch forms 1, 1+ax, 1+bx, 1+cx, and a rational marked column u. Use the slopes of these forms, with zero for the constant row. With the row order chosen to give 0<h/d<1, its invariant is

    h/d = (Q−P)(1+Ru)/((R−P)(1+Qu)).

At a positive integral target column x and target rows a, a+j, a+k, let A=1+ax, B=A+jx, C=A+kx, E=hA−(d−h)xj. The row invariant imposes E k=dAj and E C=hAB. In particular E>0. If the anchor is square-marked, then E h is a rational square. Since it is integral, it is an integer square. Write h=h₀h₁² with h₀ squarefree. Then E=h₀e² for a positive integer e. Also E divides h d A², by multiplying E=dA−(d−h)B by hA and using E C=hAB. Thus e divides h₁ A times the largest s with s² dividing d. Enumerating those divisors, then checking j=(hA−E)/((d−h)x), k=dAj/E, supplies all allowable row gaps at the anchor, with no upper bound on the other two rows. For direct gap enumeration, E divides Aj(A+xj) by Bézout for h,d; this supplies the finite lower test recorded by the program. Five exact algebraic identities in AnchorRatio.lean passed the pinned Lean kernel with the axiom list in anchor-ratio-lean.txt.

Build the source rational points by signed Mordell–Weil words and every two-torsion translate. All four distinguished branch choices and the two real components enter the scan. Once the old and new anchor and all three new rows are fixed, the fractional linear map on input coordinates is determined. Its numerator and denominator give an exact integral-image test. All reported hits are rechecked on the actual primitive cubic.

The separate follow-up of six two-mark models checked 37,282 norm candidates through input 10^1000 using the local-fiber Pell projection procedure. One gained the third input 4488, on (1,280,1121). Five retained exactly two within that range. The short 11-source two-step subgroup scan has exactly the cutoffs in anchored-eleven.jsonl. Further coverage and unbounded-gap results appear in subsequent ledgers.
