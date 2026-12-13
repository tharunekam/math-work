# Primitive parity-switched conjugate triangles and actual bisector product budget

Research only. This is a different construction from the foreground equal-norm ternary excursion words: local triangles are isolated by rational CRT blocks of distinct norms, and the color condition is parity of nonzero digits. It is also different from the preceding fixed center/rectangle roles, whose complete raw spectra share the full product P.

## A. Exact balanced construction with pair-dependent block divisors

Choose k>=2 pairwise disjoint nonempty finite sets of odd split rational primes. Write Q_j for their squarefree products, P=product Q_j. Select a Gaussian integer gamma_j of norm Q_j using exactly one Gaussian prime above each constituent rational prime. Let
u_j=(P/Q_j) gamma_j, v_j=(P/Q_j) eta_j conjugate(gamma_j),
where eta_j is any Gaussian unit. The full point alphabet consists of the integer planar sums z(x)=sum_j x_j, x_j in {0,u_j,v_j}. At any p|Q_j, all other block terms vanish modulo p and u_j,v_j are nonzero vectors on the two different isotropic lines. Thus the 3^k sums are distinct (their CRT residues decode every digit).

Partition by parity of the number of nonzero digits. Even and odd sizes are (3^k+(-1)^k)/2 and (3^k-(-1)^k)/2. For k even remove the word with v in the first two blocks and zeros elsewhere. For k odd (necessarily >=3), remove the all-u word. This yields two disjoint integer masks of size n=(3^k-1)/2 each. It preserves the zero word, every singleton, and every two-u word.

For ANY mixed edge, the local digit pair is either
* identical: Q_j divides both components, so Q_j^2 divides its squared norm;
* one zero and one nonzero: every p|Q_j divides the norm and the difference is primitive modulo p, lying on the line determined by its actual nonzero digit;
* two distinct nonzero digits: every p|Q_j fails to divide the norm, since both split components are nonzero.
The number of blocks of the second kind is odd, so every actual mixed norm has a nonempty prime-block divisor. The selected prime-block hit profile and Gaussian orientation vary with the pair. This is not a common scalar norm multiplier. Indeed the edges 0 versus u_j have norms P^2/Q_j, whose gcd is P. For each j, choose l!=j; the edge u_j+u_l versus v_j is mixed, survives trimming, and its norm is coprime to Q_j. Hence the actual complete squared-distance spectrum has gcd exactly one. No filler primes are needed.

All points lie in the disk of radius R=P sum_j Q_j^(-1/2) about zero. To obtain arbitrarily widely separated prime blocks with growing weighted prime mass, for each k choose the first block after k^4, and each following block after any prescribed separation factor times the previous maximum. The classical divergence of sum_{p=1 mod 4} log(p)/p (e.g. from the prime number theorem in this progression) lets each finite block have mass at least 1. All Q_j>=k^4, so R/P<=1/k, the mass is >=k, and all primes are active in the preceding hit/miss witnesses. This is genuinely subperiod and primitive, but its physical height may be enormous relative to n. No polynomial-height assertion.

The complete untrimmed signed difference-vector set A-B union B-A consists exactly of the 7-symbol block words with an odd number of radial symbols (the four symbols +/-u_j,+/-v_j). The three nonradial symbols are 0,+/-(u_j-v_j). They are distinct modulo every p in the block and hence yield distinct global vectors. Each such vector word has endpoints of opposite parity, by choosing realizing local pairs. Its cardinality is (7^k-(-1)^k)/2. Trimming one point destroys at most 2n signed vectors, and any word with a zero slot has at least three realizations, hence survives. Thus the actual attained vector count V satisfies
 (7^k-(-1)^k)/2 - 2n <= V <= (7^k-(-1)^k)/2.
The actual scalar palette K is at most V/2 (antipodal pairing), and at least V/max_{1<=s<=4R^2} r_2(s), where r_2 counts integral vectors of norm s. Neither estimate proves the required little-o. The experiments enumerate the complete cross scalar palette, including all mixed types, rather than treating this upper envelope as an attained count.

## B. Arbitrary-mask actual pair-dependent bisector product

Let A,B be arbitrary disjoint finite integer masks, with common disk diameter L. Select any pairwise coprime odd prime powers q=p^e (split is sufficient; the proof also works whenever the relevant primitive isotropic vector exists). Fix distinct targets b,c in B, and let M be the number of actual pins a in A with N(a-b)=N(a-c). Write c-b=g u, with g>0 the integer coordinate gcd and u primitive. Let J be the product of selected q for which b=c modulo q. Let I be the subproduct over those q for which at least one of these actual equidistant pins has a-b primitive modulo p and isotropic modulo q. The pin can depend on q. Then
   J | g, I | N(u), and J^2 I | N(c-b).
Indeed q|g, the equality of squared distances gives 2(a-b) dot u=g N(u); oddness and q|g imply q|(a-b) dot u. If a-b=(x,y) with x unit modulo p, multiply N(u) by x^2 and use
 x^2 N(u)=(x u_x-y u_y)(x u_x+y u_y)+u_y^2 N(a-b).
The right side vanishes modulo q; interchange x,y if needed. Pairwise coprimality gives I|N(u).

For M>=2 put C=binom(M,2), and let C_q count actual unordered pairs of these M pins congruent modulo q. Integer bisector points are a0+t Ju, t integer, where in this sentence Ju denotes the quarter-turn of u (not the scalar product J). Primitivity proves the integer parametrization by Bezout. Congruence of two pins modulo q is equivalent to q dividing their parameter difference. The actual nonzero differences have |t_i-t_j|<=L/sqrt(N(u)). Multiplying over the pairs and using coprimality yields
    (L^2)^C >= I^C product_q q^(2 C_q).
This is an exact actual collision constraint even when no common core or common prime divisor survives. The weaker local tag estimate follows by retaining only good pins: if m_q pins have one permitted residue, C_q>=binom(m_q,2); with two permitted residues, C_q>=binom(m_q,2)-floor(m_q^2/4). At rectangle primes in I, all good pins have the same actual tag by the primitive isotropic perpendicular argument in MIXED-BISECTORS.md. No claim that bad pins can simply be deleted at zero cost. Summing the logs with weights C over actual target pairs gives a two-pin collision budget. This by itself is a necessary condition, not an upper bound or a complete root solution.

Review: I and J are scalar products, whereas the quarter-turn is an operator. The mixed primitive assumption is needed only at one actual pin per prime for I|N(u); no global divisibility assumption. M=0,1 causes no problem for the secant divisibility and no nontrivial product bound. Exact products (rather than rounded logs) are used in the experiment. Center-arm parity is not an independent radical basis: every coordinate is a Gaussian integer, and the norm collisions are measured, not presumed. Same-worker review only.
