# Adaptive index choices and the number of small divisors

Consider a prime root m in (X,2X] and two supplied Fibonacci indices in logarithmic ranges of length comparable to log X. Hold one index fixed. The other, denoted k, makes a change h from a fixed finite set of nonzero integers. Write Δ_h(k) for F_(k+h)−F_k in the ordinary coordinate, or F_(k+h)²−F_k² in the squared coordinate. The contribution C of the held coordinate's replacement can be any integer. The residual is r=m²−C−Δ_h(k). The rule that selects (h,C) may depend on the full original input and private randomness.

Fix a root lookup modulus M and a function L(m) tending to infinity. For either orientation the preceding two uniform translation results supply a fixed index modulus U. The public input V consists of the held index, k modulo U, and m modulo M. Fix an integer N. For all sufficiently large X there exist finite test-prime sets for each h, all below both m and L(m), with the following property. Let D select any subset of the rectangular prime-and-index inputs with density at least d>0. Take the uniform law on D. If an adaptive rule outputs a positive residual having at most N/8 distinct proper divisors from its test-prime set with probability ρ, then in natural logarithms

    I((m,k); (h,C) | V, D) ≥ ρ [N log(16/15) + log(d/2)] − log 2.

The conditioning on D denotes sampling from the restriction to D. The conclusion applies when C encodes an unbounded alternative index; there is no bound on the number of possible outputs. The same estimate holds directly for the alternative-index output by data processing when C is computed from it and V. Each orientation has its own public and hidden variables.

## Exponentially small exceptional set for every fixed translation

Use the auxiliary primes of UNIFORM-INDEPENDENT-COORDINATE-TRANSLATES.md or UNIFORM-INDEPENDENT-REPLACEMENTS-BOTH-COORDINATES.md for the chosen orientation. After conditioning on V, their k-periods are independent between groups. For a fixed h and C and a fixed residue of k modulo U, choose N groups each with reciprocal weight Σ 1/(q−1) in [1,2]. For every prime q in a group, at least one third of the k classes in its conditional period make C+Δ_h(k) a nonzero square modulo q. The finite menus can use a common public modulus. For the cubic construction take the compositum for the finite shifts before choosing U. In the quartic construction all larger primes obey the same exclusions on their period factors. The prime groups may be chosen separately for each h.

For group g let Y_g be the sum of 1/(q−1) over these square-valued primes at the selected index k. Then 0≤Y_g≤2, E Y_g≥1/3, and the Y_g are independent. Conditional on k, the unit residue of m is independent across every test prime. There are exactly two successful root residues at each nonzero-square prime. Let Z count this subset of divisors of r. In the product residue model,

    E[2^(−Z) | k] = ∏_(square-valued q) (1−1/(q−1)) ≤ exp(−Σ_g Y_g).

The convex chord bound exp(−y)≤1−(1−exp(−2))y/2 on [0,2] gives E exp(−Y_g) ≤ (5+exp(−2))/6 < 6/7. Markov's inequality therefore gives

    Pr[Z≤N/8] ≤ [2^(1/8) · 6/7]^N < (15/16)^N.

The final rational comparison is 2·32^8 < 35^8. Counting only prime divisors in the indicated subset can only decrease Z. All the estimates are uniform in C, including exceptional translates of the cubic; the split-prime choice makes its double-root cases have the required positive square density.

Fix N before passing to X. Periodicity on the full k interval and the prime number theorem for each of the finitely many fixed root progressions give total-variation convergence, uniformly over the residue subsets selected by C. Uniformity holds after conditioning on V because the only varying public coordinate is the held index, which does not affect the full rectangular sampling law. For fixed C, h, k and V, equality r=q for any particular test prime allows at most one positive m. Its contribution vanishes uniformly because the number of primes under test depends only on N. Finite boundary indices k+h<2 can be omitted. Hence for all sufficiently large X, for every fixed (h,C) and public class v, the probability in the rectangle of a positive r with at most N/8 distinct proper test-prime divisors is at most δ_N=2(15/16)^N. Enlarge the X threshold to put every test prime below both m and L(m).

## Adaptive outputs and the original Fibonacci input region

Let W=(m,k), T=(h,C), and let P be the actual law of (V,W,T) under D, allowing any dependence of the rule on W. Introduce the law Q=P_V P_(W|V) P_(T|V) formed from these restricted marginals. For event A that the selected residual is positive and has at most N/8 proper test-prime divisors, Q(A)≤δ_N/d. Indeed, write the conditional average as a sum over v and t and replace each restricted mass of (v,w) by its rectangular mass divided by Pr_rect(D). For each v,t the resulting conditional rectangular probability of A is bounded by δ_N. This argument requires only the global lower density of D; individual public classes may be sparse or empty in D.

The relative entropy D_KL(P∥Q) is I(W;T|V,D). The log-sum inequality for A and its complement bounds it below by the binary relative entropy of P(A)=ρ and Q(A). Dropping the nonnegative term (1−ρ)log[1/(1−Q(A))] and using binary entropy at most log 2 gives

    I(W;T|V,D) ≥ ρ log[1/Q(A)] − log 2.

This proves the stated bound. The information identity and the log-sum inequality are also treated in Polyanskiy and Wu, *Information Theory*, MIT 6.441, chapters 2–3: https://ocw.mit.edu/courses/6-441-information-theory-spring-2016/pages/lecture-notes/.

The original region has a lower bound of order (log X)² distinct eligible offsets per prime root. Thus D may select one supplied representation for each eligible original offset in a common bounding rectangle. Taking thresholds successively yields some N(X) tending to infinity, with no rate asserted. Any rule whose conditional mutual information is o(N(X)) then succeeds on a vanishing fraction of these inputs. In particular, adaptively choosing among at most exp(o(N(X))) alternatives cannot rescue a positive fraction when the probed index change stays in the fixed nonzero menu. The original existential problem allows both coordinate changes to grow and remains open.
