# Six off-conic specializations with an independent fourth integral input

Take b=12t+7 and c=(t+1)b+1. Christopher Sadowski's t and 4t+1 are positive square inputs at every t≥1, as is H=(16t²+20t+5)(144t³+276t²+157t+24). The two conic conjugates apply when 33t²+46t+17 is square. These are the only extra occurrences in the *full integer parameter rectangle* 1≤t≤50,000, 1≤x≤65,536 after removing the prescribed marks:

| t | Extra x |
|---:|---:|
| 7 | 447 |
| 33 | 1053 |
| 44 | 34224 |
| 808 | 38808 |
| 10936 | 168 |
| 47905 | 9961 |

All six parameters are off the five-input conic. The rank on each curve is at least three, and the indicated point, together with the original points at t and 4t+1, generates a free rank-three subgroup. This statement is independent of the rectangle.

In the monic chart X=bcx, Y=bcy, the equation is Y²=(X+b)(X+c)(X+bc). At t=7,33,10936,47905 apply rational 2-descent to the three positive points and the torsion pair (−b,0),(−c,0). For each point record the square classes X+b and X+c. At a zero coordinate use the product of the other two factors in its place. Each row in the receipt tests a quadratic character at a prime on one of these two coordinates. The five-bit vectors are independent, proving independence modulo 2. In particular the free parts of the three positive points are independent: a relation among them modulo torsion, divided through by an appropriate common power of 2, would contradict either their mod-2 independence with rational E[2] or the independence of the two E[2] images, which rules out rational 4-torsion.

At t=44 and 808 use primes of good reduction at which the finite group order has valuation exactly one at 3. Multiplication by one third of that order gives an order-three cyclic target. Express its three images relative to the first nonzero image, giving the rows in the receipt. Three independent rows prove independence modulo three. In each case another listed good prime has group order coprime to 3, with residue characteristic different from 3. Thus the rational torsion contributes no mod-three class. The same computations at 5 and 7 independently verified the three directions at both parameters.

The rectangle uses quadratic residue tables followed by exact integer square roots. Across 3,276,800,000 parameter/input pairs, 4,285 retained cases needed an integer square root after the known t and 4t+1 were skipped. The only five-mark fibers encountered were the three expected conic controls t=4,47,9932. Existing whole-fiber proofs apply to them. On each of the six off-conic fibers, every signed sum of the three positive points of total coefficient size at most 9 was tested, together with every rational two-torsion translate. All 579 distinct nonzero abscissae per fiber were visited before the translates. These gave precisely the four known positive marks. The point at zero differs from the point at t by a sign and two-torsion, as the program checks. The integral counts in the rectangle and in the signed balls have their indicated finite scopes.
