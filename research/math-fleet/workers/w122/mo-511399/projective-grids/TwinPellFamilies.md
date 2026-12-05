# Two distinct completions for infinitely many pairs of inputs

For every t≥2 put L=2t(2t−1)(4t−3), a=16(4t−3), b=La+1, and h=4L−1. The distinct coefficient triples (a,b,1) and (a,b,h²) both take square values at the positive inputs m=t−1 and n=L−1. Indeed 1+am=(8t−7)², 1+bm=t(32t²−48t+17)² and 1+h²m=t(64t³−112t²+56t−7)². At the other mark, 1+bn=L(1+an) and 1+h²n=L(4L−3)². The original factors for c=1 are 1+m=t and 1+n=L. For distinctness, 1<a<b<h² follows from a=16(4t−3)<4L for t≥2 and b=La+1. TwinPellFamilies.lean and its kernel receipt verify the factor identities and their combination.

Further coefficient pairs follow by setting D=L/t, q=8t−5, so q²−4D=1. For any integer k write (1+√D)(q+2√D)^k=V+U√D. Whenever a=(U²−1)/(t−1) is a positive integer, take b=La+1. Then 1+am=U² and 1+bm=t V². The same equalities at n as above apply to all such pairs. The displayed polynomial family comes from k=−1.

The bounded kernel search in paired_completions.py enumerates all 1≤a<b≤1000000 on all 24 input families 2≤t≤25 that take the two given values for c=1 or c=h², subject to distinctness. The search computes squarefree parts of 1+ma and 1+na using prime-square progressions. It performs an exact pair comparison after hashing. This yielded 15 coefficient pairs and 26 admissible triples, including (1,6,59149) with the third positive mark 9857.

The tested positive Pell orbits at t≤10000, 1≤|k|≤18 and the bounded kernel pairs gave 33106 distinct models. Exact sieve and integer square tests for every positive x≤2000000, together with the two constructed marks at their full height, produced 33105 two-mark and one three-mark model. The three-mark model was (1,6,59149). In all 999 input families 2≤t≤1000, a separate divisor computation returned exactly m,n as the possible positive inputs common to c=1 and c=h² for *any* choice of a,b. This also determined the full positive intersections on the 4086 paired constructions in that range.

The full-curve count at two million leaves larger inputs on individual fibers open. The common-input bounds are unconditional in the input height.
