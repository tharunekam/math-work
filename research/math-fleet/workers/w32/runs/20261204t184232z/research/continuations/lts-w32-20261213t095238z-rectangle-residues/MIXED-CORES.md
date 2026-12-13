# Mixed line/star/rectangle cores and actual balanced masks

Research only. This extends RECTANGLE-CUBIC.md to the other alternatives of the cap-free stability theorem.

## Global two-color bound

Take distinct odd split primes and let the original balanced integer masks have size n per color, radius rho, and complete palette size K. At each p suppose the bad mixed norm-residue fraction eps_p is <1/9. Use the cap-free local extraction, writing L for the product of common-line primes, S_A for the product of primes with A concentrated on a single center and B on its cross, S_B for the reverse, and T for the product of rectangle primes. Set P=L*S_A*S_B*T, S=S_A*S_B. Empty products are 1. If E=sum sqrt(eps_p)<1/3, union bound gives both cores at least n(1-3E). Let s be the smaller actual core cardinality, m=ceil(s/K). For m>=2, choose any one pin of each core and an attained fiber of at least m targets; retain m targets in each.

For a pin in A the pairwise divisors of actual equal-distance target secant norms are:
- at a line prime, p for every pair (the two targets lie on the same isotropic line);
- at an S_B prime, p^2 for every pair (both targets at the same atom), improved to p^3 if the pin is not at the center residue;
- at an S_A prime, p for targets on the same arm of the cross through the center; assign the center itself to either arm, since it belongs to both;
- at a rectangle prime, p^3 for targets with equal binary tags, by the cubic tangent theorem.

These are integer divisors of actual secants, not merely permitted residue classes. The other pin interchanges S_A and S_B. For each binary partition there are at least C-floor(m^2/4) matching pairs, where C=binom(m,2). Set lambda=(m-2)/(2(m-1)), a lower bound on the matching fraction. Multiplication of the pair constraints and use of N(secant)<=4 rho^2 give

    4 rho^2 >= L*S_B^2*(S_A*T^3)^lambda,
    4 rho^2 >= L*S_A^2*(S_B*T^3)^lambda.

Hence in particular the geometric mean gives

    4 rho^2 >= L*S^(1+lambda/2)*T^(3 lambda).

Define D=log(L*S^(5/4)*T^(3/2)/(4 rho^2)). If D>0 then

    m <= 1 + (log(S)/4 + 3 log(T)/2)/D.

If m=1 the same upper bound is automatic. If S=T=1, the positive margin means m must be 1. Since K>=s/m, a positive fixed-power margin D>=delta log P and E uniformly below 1/3 force K>=c(delta,E)n. The two separate inequalities may be sharper when the stars are unevenly split. This extends the subpower obstruction to mixtures with concentrated atoms and no common global line. No raw gcd or diffuse atom bound is assumed. It is a restricted obstruction; it does not claim that an arbitrary planar configuration exhibits these local incidence hypotheses.

## Balanced actual mixed construction

For p=a^2+b^2, gamma=a+ib, scale each local digit by P/p and optionally rotate by a Gaussian unit. Use local alphabets:
- L: both colors {gamma,-gamma};
- A: A={0}, B={gamma,-gamma,conjugate(gamma),-conjugate(gamma)};
- B: reverse;
- R: A={a,-a}, B={ib,-ib}.
Take full Cartesian signed sums. Equal numbers of A and B star positions make both cardinalities 2^k (k total primes). Local residues distinguish each digit, and at least one star or rectangle position guarantees disjoint colors. Every mixed squared distance is divisible by P. Local difference residues distinguish their actual difference vectors: the L alphabet has exactly three differences, every other position four, so the complete difference-vector count is exactly 3^l*4^(k-l) for full masks. Central symmetry gives the upper bound K<=3^l*4^(k-l)/2; the actual K is computed separately. The upper bound is not a little-o estimate.

All local digit distributions are centered and their norm squares <=p, so the same second-moment argument as in RECTANGLE-CUBIC.md retains >=3/4 of each color in radius 2P sqrt(sum 1/p), with balanced trimming. This permits arbitrarily separated blocks, growing weighted mass, and R/P tending to zero. The raw distance gcd includes P; dividing by it is a similarity, not an assertion that the normalized coordinates are integral.

18 full and shortest-half actual configurations use three pools (6,8,10 primes) with gaps up to three orders of magnitude. All 18 raw physical radii are below P. Full n=1024 line-rectangle case has 39,365 actual labels vs 262,144 for the all-rectangle comparison at same prime pool and n; full mixed star/line/rectangle has 69,968; heavy-stars has 93,248. The rotated full all-rectangle comparison radius is somewhat smaller, so this is not an identical-radius comparison. The compact checkerboard K=398 decisively beats all these masks. The actual max pinned fiber is 1 in star-containing masks and 2 in line-rectangle masks. Thus the genuine palette improvements are far from root scale. The finite experiments do not establish asymptotic lower bounds outside the proved margin regime.

Independent Python replay uses Cartesian products, actual residues, actual vector difference sets, and complete distance fibers, not JS tag words. It covers 4,193,280 mixed edges across 18 configurations and 37,884 valuation checks; all counts match the JS outputs. The noncenter star improvement is included in the checker, although star-containing configurations had no actual pinned collisions. An independent direct call to replay.verify on the bonus determinant witness returns n=3,K=7,P=1885,gcd=1885,R2=1524965,maxima=[3,1],collisions=[3,0],checks=9,sharp=5,triples=1,det_bonus=1,edges=9. The three small no-witness searches in bonus.py are bounded to their stated P and L ranges, not general nonexistence results.

A separate exact enumeration reviews the cap-free local classification: all 261,121 nonempty uniform support pairs in a 3x3 grid were considered, 627 were eligible and all had zero bad mass; 5,000 seeded weighted perturbations in a 5x5 grid gave 706 eligible positive-bad cases. Every eligible case satisfied at least one alternative; these tests are not a proof and the positive-bad cases were generally loose (all satisfied both line and star error bounds). The proof is the good-anchor argument, not the experiments.
