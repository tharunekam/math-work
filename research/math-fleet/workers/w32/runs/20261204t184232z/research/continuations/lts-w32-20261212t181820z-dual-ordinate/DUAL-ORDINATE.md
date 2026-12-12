# Dual ordinate grids and a unitary-divisor window for actual fibers

Research only; not a solution to Erdos661. Generation 151 is live, so this is the delegated separate construction, not the root or aggregate checker.

## Arbitrary rational ordinate masks

Assume the horizontal coordinates of both colors are integers and ordinates are rational. Fix a pin. If the reduced vertical displacement is u/q (q>0, gcd(u,q)=1), an attained squared label has the form x²+u²/q² with integer x, and its reduced denominator is exactly q². This also handles u=0 with q=1. Thus an equal label at the same pin must have vertical displacement v/q with gcd(v,q)=1, and (u-v)(u+v)=q²(y²-x²) for integer y.

Suppose q>1 is odd and all vertical displacements at the pin have absolute value at most R. For any prime power p^e exactly dividing q, p cannot divide both u-v and u+v, since then it divides 2u. Hence p^(2e) divides one of u-v or u+v. If any p^(2e)>2Rq, one of those factors vanishes, so v=±u; for each vertical coordinate there are at most two horizontal coordinates at the prescribed distance. The actual pinned fiber capacity is at most four. This works for variable masks, not just the reciprocal fan.

More generally suppose q>2R and q>1 odd. Let W(q,R) be the number of proper unitary divisors d of q (1<d<q, gcd(d,q/d)=1) satisfying d²<=2Rq and (q/d)²<=2Rq. Assign the prime powers of q to the factor u-v or u+v. For v not ±u, both factors are nonzero, bounded in absolute value by 2Rq, and divisible by d² and (q/d)² respectively. The pure patterns d=1,q are impossible because q²>2Rq. For each eligible mixed d, CRT uniquely determines v modulo q² from v≡u mod d² and v≡-u mod (q/d)². Since the allowable interval [-Rq,Rq] has length strictly less than q², it contains at most one representative per pattern. Therefore actual fiber capacity <=2(2+W(q,R)). This is a necessary window, not a lower bound on the number of realized labels or an assertion of attainable multiplicities. It applies to arbitrary disjoint rational-ordinate masks and includes widely separated split-prime blocks. If all denominators at a pin satisfy these hypotheses with W bounded uniformly, the resulting linear lower bound excludes the requested little-o scale; for other denominators the theorem makes no claim. A single dominant prime power gives the stronger capacity four even without q>2R. No assumption on horizontal radius is used.

## Exact construction outside the binary sign cube

Let P,Q coprime positive odd integers >h>=1, M>=2. At integral scale D=PQ take
A={(xD, ±kP²): 0<=x<M, 1<=k<=h},
B={(uD, ±lQ²): 0<=u<M, 1<=l<=h}.
Both colors have n=2Mh and are disjoint: equality would force P²|l and Q²|k. The comparison C=iB has exactly the same individual endpoint norms and cardinality; it is disjoint from A since equality in x forces P|l. No prime in PQ divides (P²-Q²)², and the complete palette contains this label and this label plus (PQ)², so the integral squared-spectrum gcd is exactly 1. (The two edges use k=l=1 and horizontal separations 0,1.)

The actual squared-distance label in a (k,l) class is
D²(d²-2εkl)+k²P⁴+l²Q⁴, d=0,...,M-1, ε=±1.
Reduction modulo Q² recovers k² modulo Q², and modulo P² recovers l² modulo P². Since k,l positive and <min(P,Q), the actual label recovers (k,l). No different classes intersect. For fixed (k,l), both signs attain M distinct labels. An intersection occurs precisely when d²-e²=4kl, 0<=e<d<M. Equal parity gives unique positive integers a=(d-e)/2 and b=(d+e)/2 with ab=kl, a<=b, a+b<M. Conversely each such factor pair yields exactly one intersection. Thus the exact full palette is
K=2Mh² - sum_(k,l) #{a|kl: a<=kl/a, a+kl/a<M}.
In particular K>=Mh²=nh/2, ruling out root compression for every choice of growing M,h in this regime. The construction has actual label coincidences (not just residue coincidences), but cannot improve the asymptotic scale. Even with arbitrary masks in these coordinate alphabets, any fixed pin label identifies the opposite row magnitude, leaving at most four targets (two signs and two horizontal coordinates), so K>=max(|A|,|B|)/4 for nonempty masks.

P and Q can be products of split primes from arbitrarily separated blocks, but simply increasing their weighted mass does not help: the row decoder persists. No effective subperiod assertion: primitive coordinates have horizontal spacing PQ and the radius is at least PQ. Nor are all input primes asserted active merely because they occur in PQ. The orthogonal control is deliberately poorly aligned; its larger palette is evidence of actual compression relative to that control only, not superiority to the best square lattice. This is not a one-sided thinning construction.

## Verification and review

15 parameter cases (30 complete configurations), 2,184,192 mixed edges per implementation and 1,092,096 actual modular decoder checks in the expanded-norm JS replay. The independently executed Python Cartesian implementation agrees on every common field of the results, including min pin count and primitive gcd; JS counts overlap by squared differences, Python by divisors. Both enumerate every mixed edge, including signs and horizontal offsets. For n=512 the actual K is 3943 vs 254016 for the rotated control; exactly 153 classwise sign overlaps, in addition to translation-based reuse. Every tested configuration has gcd one. The prime selections and comparison controls are discretionary. Tests are finite and are not an asymptotic or effective subperiod certificate. Ordinary proof review and independent arithmetic implementations were performed by the same worker, not an external reviewer. Four elementary Lean interfaces are uncompiled (local lean not found), not a kernel-verified proof of the whole theorem. Original checker runs 47454568642 and 47457039329 and research checker 48973042367 reconfirmed completed successful jobs; no new checker was invoked on this delegated scope. The official target page was inaccessible during this run.

Next: explore variable correlated rational abscissa masks as well, since the integer-abscissa decoder otherwise fixes the reduced vertical displacement denominator. To advance the balanced root, seek actual overlapping class palettes with growing fiber capacities across many pins, not only sign collisions or a weak rotation control. Retain the epsilon/H criterion and exact filing order.
