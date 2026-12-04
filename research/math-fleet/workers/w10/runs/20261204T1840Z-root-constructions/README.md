# MO511399: exact four-mark integral-slope constructions

The root problem remains unresolved. These computations supply no six-input witness, Lean proof, checker receipt or new submission.

## Rectangular marks

For prescribed positive integer marks (1,p,q,pq), let R=pq, S=(p+1)(q+1), D=(p-1)(q-1). If the dual quartic at a positive integer a is a square y², then Z=2Ra²+Sa+2 and h=Z−2y satisfy 0<h<D²/(4R). Thus every integral slope is recovered by solving (D²−4Rh)a²−2hSa+h²−4h=0 for the finite integer h range. The source checks each recovered ordinate exactly. For 2≤p≤50 and p<q≤150 this completes every positive integral slope, without a slope cutoff: 6,076 quartics, 57 slopes in 56 nonempty quartics, at most two per quartic. There is no triple of distinct positive integral slopes in this region. This does not cover arbitrary four marks or arbitrary six-point configurations.

## Arbitrary four marks with square product

For x1,x2,x3,x4 distinct positive integers and P=x1x2x3x4 square, choose a pairing and write A=x1x2, B=x3x4, S=B(x1+x2)+A(x3+x4), T=A+B, D=B(x1+x2)−A(x3+x4), E=B−A. Set U=2Pa²+Sa+T. Then U²−4P∏(1+xi a)=(Da+E)². A square ordinate gives integer h=U−2√P y≥0, bounded strictly by (|D|+|E|)²/(4P) for a≥1. All a are therefore recovered from (D²−4Ph)a²+(2DE−2hS)a+E²−2hT+h²=0, including degenerate linear cases and h=0. The best of three pairings reduces the finite work. Direct BigInt square checks verify every recovered a.

For four marks between 1 and 60 inclusive: 4,518 quartics, 4,104,336 gap-parameter cases, at most one positive integral slope per quartic. No coefficient triple arises in this range. This is a scoped finite input search with complete positive integral slope enumeration, not a nonexistence theorem for the root.

## Parallel work and publication

The same owner's variable-anchor packet is at a7c1bfd49ed7bbd7f480e08769938cb2ee5f65e1, runs/20261204T1840Z-mo511399-variable-anchor. The independently archived three-PR followthrough is at 02f3cc81129d0f90e6804a39aa737d965c0e6940, runs/20261204T1840Z-three-full-pr-followthrough: PR179759, PR179310, PR177886 remain open at unchanged heads, have original-checker accepted receipts, and have no review-requested fix. Their 36 checker/statement comparisons match current canonical source; acceptance is still pending.

The local execution service failed during this continuation. Exact computations here ran in JavaScript with integer arithmetic; no Lean execution is claimed. Work is saved on the existing W10 branch and the unchanged original ownership planner is available through a read-only hosted runner. Original problem source: https://mathoverflow.net/questions/511399/how-often-can-an1bn1cn1-be-a-square .
