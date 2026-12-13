# Orbit-conditioned relation sieve: uneven total height and arbitrary positive-density submasks

Research only. This strengthens AVERAGED-RELATION-SIEVE.md in three respects: total height instead of individual height, polynomially growing q, and arbitrary fixed-positive-density masks. Ordinary proof using the same cited finite-field Halasz theorem; not Lean verified.

## Theorem

Let q=q_b be an integer >=3 with q<=b^D for some fixed D. Use the generation 164 zigzag word construction with b pairs of positions, private disjoint squarefree split-prime products Q_j, all p|Q_j > max(16,2q^2), arbitrary Gaussian unit phases, and total height

  log P=sum_j log Q_j <= C b log b

for fixed C. Individual blocks may be superpolynomial and arbitrarily uneven. Set m=2q, n=m^b/2.

(A) For the complete colors the exact attained palette K satisfies log K = log V + o(b), with V=((6q-3)^b-(-(2q-1))^b)/2. In particular K/n=((6q-3)/(2q))^b exp(-o(b)), where the formula uses a possibly varying q.

(B) For ANY submasks A',B' of the respective colors, each of size at least c n for fixed c>0, their complete actual palette K' satisfies

  K' >= n * 2^(b/2-o(b)).

Constants and o(b) can be chosen uniformly over all such submasks, q, phases and block choices at fixed C,D,c. This excludes both balanced and fixed-positive-proportion certificates from the family at total logarithmic height O(b log b), even if the constants c or the imbalance H depend on the desired accuracy. It does not exclude arbitrary sparse masks with densities tending to zero rapidly or irregular superlinear-logarithmic total height.

## Orbit selection

We use either independent uniform choices of local differences (for A), or independent uniform local ordered word pairs followed by taking their difference (for B). In both cases local difference distributions are symmetric under negation, with mass at zero <=1/6. For B the zero probability is exactly 1/(2q); for A it is 1/(6q-3). Condition on all unordered sign orbits {d_r,-d_r} for the b local difference pairs r. Each nonzero orbit gives an independent fair sign. Choose a deterministic representative d_r, and set a_r=d_(2r) w_(2r)+d_(2r+1) w_(2r+1) (indices 0-based). Distinct nonzero local orbit representatives need not give distinct modular residues.

At least 3b/4 blocks have Q_(2r)Q_(2r+1)<=b^(4C), by the total height assumption. Discard additionally blocks with either Q_j<=2hq for fixed integer h>=1. If q>h this cannot occur since all private primes exceed 2q^2; otherwise there are at most 2h^2 such blocks by distinctness. With probability 1-exp(-Omega(b)), at least b/2 remaining blocks have nonzero orbits (Chernoff, or stochastic domination by Bernoulli(5/6)). Keep just those as a sign list J of size >=b/2. Condition also on all other signs if desired. For r in J, a_r is nonzero by private-prime injection. Its normalized Gaussian integer

  H_r = a_r / product_{j outside the two slots of r} gamma_j

has N(H_r) <= (2q)^2 Q_(2r)Q_(2r+1) <= 4 b^(2D+4C). Thus each H_r has at most O_{C,D}(1) distinct rational prime divisors >sqrt(b). Across all r in J there are O(b) prime-block incidences for such primes. Call a prime bad if it divides at least b/4 of these norms. There are O(1) bad primes, independently of the actual orbit choices. Any other prime >sqrt(b) leaves at least b/4 nonzero weights in each component, excluding at most the one block containing that prime. This conclusion does not assume random residue orientations.

## Bound extra selected prime factors

For v=sum epsilon_r a_r (including excluded blocks with their signs), define S by nonzero coordinates of the local patterns, L=N(v)>0 and M=L/product_{j notin S}Q_j as before. S is independent of signs. A selected p in slot j has exactly the same two alternatives as in the first proof. If d_j!=0, only the complementary split component of v can vanish; if d_j=0, divide by gamma_j and check both components. In each case for blocks r other than the block containing j the coefficient reduces to H_r times a unit in the component under consideration: for d_j=0 the removed gamma_j is precisely the only nonunit factor of the product outside r at that component. For d_j!=0 the complementary component of gamma_j is already a unit. Other omitted factors have norms prime to p. Thus for a nonbad selected p>sqrt(b), at least b/4-1 signs have nonzero coefficients. Fix any signs at zero coefficients and outside J. The elementary finite-field Fourier bound gives conditional probability O(b^-1/2+1/p) that p divides M (sum over at most two components). There are O_C(b log b) selected primes, hence expected O(sqrt(b) log b) extra selected factors, plus O(sqrt(b)) small and O(1) bad primes. All signs in a block are treated together; no independence of two slots within a block is needed.

## Higher-order sum over unselected primes

For ell unselected, component coefficients of a_r are H_r times units. Outside the at most O(1) bad primes and ell<=sqrt(b), at least b/4 entries are nonzero. Apply finite-field Halasz of order h to just the nonzero coefficients, fixing the zero-sign contributions. Its relation count is bounded by the full J list relation count. For a signed 2h-tuple with nontrivial net coefficients c_r, the Gaussian sum W=sum c_r a_r is nonzero: a nonzero c_r d_j in a slot of r has absolute value <=2hq < Q_j, so the private factors cannot all divide it. Divide W by the common product of gamma_j from the slots outside its at most 2h active blocks. The residual norm is <=(4hq)^2 times the product of Q_j in those blocks, which is <= (4hq)^2 b^(8hC). It is a nonzero integer of polynomial height for fixed h,C,D. For any unselected prime all divided factors are units. Consequently nontrivial signed tuples contribute to only O_{h,C,D}(1) primes >sqrt(b), counting both split components. There are O_h(b^(2h)) total tuples; trivial tuples (net coefficient zero for every block) number O_h(b^h). The sum of relation counts for sqrt(b)<ell<=Y=b^(h+1/2) is O(Y b^h+b^(2h)). Summing Halasz and the harmonic term gives O(log b+1), exactly as in AVERAGED-RELATION-SIEVE.md. Add <=sqrt(b) small primes, O(1) bad ones and the exponentially small probability of too few eligible nonzero orbits, multiplied by O(Y+b log b). This yields a uniform expected O(sqrt(b) log b) count of distinct split factors of M <=Y plus all selected factors of M. Ignore the all-zero tuple (or define its bad-event flag separately); its probability is exponential.

Markov implies that all but o(1) mass has <=b^(3/4) such factors. For fixed L the representative-prime support ambiguity is exp(o(b)), as before. For fixed support M is fixed, with log M<=C b log b+O_D(log b). The actual Gaussian representation bound gives at most exp(o(b)+C b log(2)/(h+1/2)) good vectors per label. This upper bound holds for the entire good-vector set defined by the factor threshold, independently of which distribution proved its high probability. (The threshold depends on h but not on the random orbit conditioning.) For each fixed h divide by this bound and take liminf, then let h grow. This gives (A) from uniform difference-vector mass, since odd mass=(1-(-1/3)^b)/2.

## Positive-density masks: actual mixed-edge multiplicity

Now use uniform independent ordered local words. The pair of global words is uniform among m^(2b)=4n^2 ordered pairs, including same-color pairs. The probability of an odd transition in each block is exactly 1/2, independently across blocks. Therefore the number t of odd local transitions is >= b/2-b^(3/4) except with o(1) probability. Because D0,D1 are disjoint, t is a function of the difference vector, not of its representation. Intersect this good event with the factor event above. For A',B' with |A'||B'|>=c^2 n^2, all but o(n^2) edges among their actual complete mixed pairs are good, irrespective of how the masks were selected.

For a specified local odd difference (r+1,r) or (r-1,r), the direction of the bit flip is forced and there are exactly q-|r| ordered word representations, at most q=m/2. For each other local difference there are at most m representations (given one word, the other is determined). Hence a specified good global difference has at most m^b 2^(-t) <= 2n 2^(-b/2+b^(3/4)) ordered word-pair representations. The private-prime injection ensures the same bound holds for its actual Gaussian vector. Combining with the good-vector multiplicity bound at one norm L gives at most

  2n * exp(- (b/2)log(2) + C b log(2)/(h+1/2) + o(b))

good edges of that label. Divide the at least (c^2-o(1))n^2 actual good mixed edges by this bound. For any fixed h,

  liminf (log(K'/n))/b >= (log 2)/2 - C log(2)/(h+1/2).

Let h grow AFTER taking liminf. This proves (B). In particular the imbalance certificate with n and floor(n/H), for fixed H and fixed proportion of full masks, cannot reach o(n/sqrt(log n)). No assertion is made about general planar configurations.

## Internal review

This version does not condition on the rare (+1,0),(-1,0) local events, which would lose strength for growing q. It conditions on complete sign orbits, then pays for modular zero coefficients by an actual prime-divisor incidence count for H_r. The common factor is removed before counting prime divisors; otherwise every selected prime could be falsely counted. At selected p in the excluded block j, the proof uses only other blocks and explicitly distinguishes absence of a digit. A fixed h allows the finite exclusions Q_j<=2hq. The total-height Markov extraction is on block products, not on individual primes. The high-probability factor condition is proved separately for vectors and for edges, and only the latter can justify arbitrary dense submasks. The edge representation bound uses odd local changes, not the count of unequal digits. No use of an upper-envelope count as an attained palette. This is a same-worker review, not an independent reviewer. The Halasz inequality is imported as a published ordinary theorem; it has not been formalized in Lean here.
