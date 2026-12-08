# All equalities between two admissible Fibonacci-square offsets

The W47 archive already contains the unconditional classification and a successful Lean 4.33.1 proof. The original mathematical record is 681511bdf83e0f4f845acdee080c40326decf285; the pinned native source is 91a86b4f4938f178f3fa98cbe7221bc76b81fda5 in ../../shift-collisions/formal/classification-native.json. Its Nat.fib interface is NatFibCollision.oriented_exact. That version begins the families at t=6 and lists nine unrestricted smaller collisions. Four of those nine are regular at t=4,5, so beginning the same two families at t=4 leaves exactly five isolated pairs. The prior admissible multiplicity correction agrees. The work here independently verifies the classification and applies it to additional domains. The newly queued native job checks only this alternate proof implementation.

For any indices i>s≥2 and t>j≥2, the equality F_i+F_j² = F_s+F_t² holds exactly in the following cases (before even imposing any parity restriction).

* For any t≥4, j=t−2 and either (i,s)=(2t−1,2t−3) or (i,s)=(2t,2t−1).
* The ordered quadruple (i,s,t,j) is (5,3,3,2), (6,5,3,2), (6,4,4,3), (7,6,4,3) or (8,5,5,4).

Every repeated representation has this orientation after swapping its two labels because F_n increases strictly for n≥2. The five additional sums are 6,9,12,17,30. The infinite families follow from F_t²−F_(t−2)²=F_(2t−2) and the Fibonacci recurrence. One derivation of the square identity factors the left as F_(t−1)(F_t+F_(t−2)) and uses the doubling formula for F_(2t−2).

## Proof of exhaustiveness

Put φ=(1+√5)/2, ψ=−φ^(−1). For t≥32 let h=i−2t, a=i−s and b=t−j. The elementary estimates φ^(n−2)≤F_n≤φ^(n−1) for n≥2 follow from induction. As F_t²−F_j²≥F_t F_(t−2)≥φ^(2t−6) and F_i≤φ^(i−1), we get h≥−5. Since F_i−F_s≥F_(i−2)≥φ^(i−4) (i≥4 follows from the first bound), and F_t²≤φ^(2t−2), h≤2.

Expanding the equality using Binet and multiplying by 5/φ^(2t) gives

    | √5 φ^h (1−φ^(−a)) − 1 + φ^(−2b) | ≤ 7 φ^(−2t).

Indeed, before division the omitted terms have absolute sum at most √5(φ^(−i)+φ^(−s))+φ^(−2t)+φ^(−2j)+2|(-1)^t−(-1)^j|. The index lower bounds give less than seven. This estimate holds uniformly even as a or b is unbounded.

Split a and b individually into the sixteen positive singleton values through 16 and the remaining ray. The expression is increasing in a and decreasing in b. At an infinite endpoint its corresponding negative power is zero. Evaluate the two endpoints in the exact ring Z[φ] and compare with ±7 φ^(−64). Signs of u+vφ are decided by comparing (2u+v)² and 5v² when necessary; no floating point or limiting approximation enters. For all eight h there are 2,312 rectangles. The checking program eliminates 2,309. Two surviving singleton cells are precisely the stated families. The only unbounded surviving cell has h=−2,b=2,a>16. The square identity turns that cell's equation into F_(2t−2)−F_s=F_(2t−2), impossible since s≥2.

For 3≤t<32 the remaining finite enumeration uses strict monotonicity to stop the search for i when F_i−F_(i−1)>F_t²−F_j². The 421,606 comparisons find exactly 56 members of the regular families and the five listed isolated quadruples. The attached exact-arithmetic verifier outputs every survivor and exceptional tuple. This establishes a classification for all integer indices. It is an auxiliary theorem towards A154258 and has its own Lean verification track.

## Counting the original offsets

Put K=log H/log φ. The inequalities F_i≤H and F_j²≤H bound a box with side lengths K+O(1), K/2+O(1). Requiring F_i+F_j²≤H removes only O(K) pairs because a discarded point has a coordinate exceeding H/2, and each boundary strip has O(1) indices in the large coordinate. Two of every three Fibonacci numbers are odd. The admissible pairs (at least one odd) therefore number (4/9)K²+O(K). Even and odd shifts each have (2/9)K²+O(K) eligible pairs. The exact classification permits only O(K) coincident pairs, so the same three leading terms hold for distinct shifts. In particular, sampling eligible pairs or distinct original offsets changes the proportion of any event by O(1/K).
