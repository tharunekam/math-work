# Growing-order sieve extends the height exclusion to o(b log^2 b)

Research only. Strengthens ORBIT-SIEVE-DENSE-MASKS.md and FIXED-SEED-SIEVE.md. Ordinary proof, not Lean verified.

## Statement

In the zigzag construction of the orbit-sieve note with 3<=q<=b^D, or the fixed Gaussian seed construction of FIXED-SEED-SIEVE.md, replace the total height assumption O(b log b) by

  log P = o(b (log b)^2).

Then log K = log V + o(b) for the full actual palette and attained oriented vector count V. For the zigzag alphabet and the code-95/119/479 transported seed, the arbitrary fixed-positive-density submask lower bound K' >= n 2^(b/2-o(b)) still holds. Thus even this range of superlinear-logarithmic height fails the epsilon/H certificate. No uniform bound is asserted at log P comparable to or above b(log b)^2.

## Proof with explicit growing parameter

Set f=max(1, log P/(b log b))=o(log b), h=ceil(sqrt(f log b)), and Y=b^(h/2). Then h tends to infinity, h=o(log b), f/h=o(1), and log Y=O((log b)^2). Here the earlier fixed-h estimates must be checked for their dependence on h, rather than using an unquantified fixed-order constant.

Condition on the independent unordered sign orbits exactly as in ORBIT-SIEVE-DENSE-MASKS.md. At least 3b/4 paired block products are <=b^(4f) by the total height assumption (for the fixed seed use the single-slot products). For zigzag discard slots with Q_j<=2hq; since the private primes exceed 2q^2, there are no such slots when q>h, and at most O(h^2) otherwise. For the fixed Gaussian seed discard Q_j <= (2h diam(C))^2, again at most O(h^2). The independent nonzero orbit probabilities are bounded below by 5/6 for zigzag and by 1-1/m for a fixed seed of size m>=2. Consequently a sign list of size >=c b for a fixed c>0 exists with probability 1-exp(-Omega(b)); take a smaller c if necessary. In either case the normalized one-group Gaussian norms are nonzero and have logarithm O((f+1) log b). Across the retained groups there are O(b(f+1)) prime-group incidences for split primes >sqrt(b). Thus O(f+1) primes can each divide the normalized norm in more than half the retained groups. Outside these bad primes, at least c' b component coefficients remain nonzero (excluding the prime's own selected group if necessary).

For selected primes the elementary Fourier atom bound O(b^-1/2+1/p) remains uniform. There are O(b f log b) selected primes, giving O(sqrt(b) f log b) expected extra selected factors, including small/bad primes and the exponentially rare sign-list failure. As before, when a digit is absent, first divide out its private gamma_j. This avoids counting forced divisibility.

For unselected split primes sqrt(b)<ell<=Y apply the finite-field Halasz theorem (Theorem 2.1 in arXiv:1910.03619v1) to the nonzero retained coefficients, t>=c' b. Use M=t/(100h), so 30M<=t and 80hM<=t. The atom bound is

  1/ell + C R_h/(2^(2h) t^(2h) sqrt(M)) + exp(-M),

with an ABSOLUTE C from the cited theorem. The first term sums to O(log Y); the last term sums to O(Y exp(-c'' b/h))=o(1).

Count ordered signed relations of length 2h in the entire retained list before excluding zero coefficients for each prime. There are <=(2b)^(2h) tuples. For a nontrivial tuple (some index has nonzero net signed multiplicity), private-prime reduction makes its Gaussian sum nonzero: the integer zigzag coefficient bound 2hq<Q_j, or Gaussian coefficient squared norm bound (2h diam(C))^2<Q_j, was enforced in the discarded-slot step. After removing the common omitted gamma factors, the logarithm of its nonzero norm is O(h f log b + log q + log h) = O(h(f+1) log b), by its at most 2h active groups and triangle inequality. Each such tuple contributes to only O(h(f+1)) rational prime factors >sqrt(b), and at most two components per prime. For trivial tuples every used index occurs at least twice, so at most h distinct indices occur. A crude uniform count is <= (2h+2)^(2h+2) b^h: choose an ordered list of at most h indices and assign the 2h positions and signs to them. This dominates the sum over all possible list lengths. The contribution of trivial tuples to the summed relation count is at most 2Y times that count.

Divide these two summed bounds by 2^(2h)(c'b)^(2h) sqrt(c'b/(100h)). The nontrivial part is at most

  O(h^(3/2)(f+1) exp(O(h)) / sqrt(b)) = b^(-1/2+o(1)),

using h=o(log b) and f<=log b eventually. The trivial part is at most

  Y b^(-h-1/2) exp(O(h log(h+1))) sqrt(h)
  = b^(-h/2-1/2) exp(O(h log(h+1))) sqrt(h) = o(1).

These bounds are valid after conditioning on sign orbits, uniformly, because for each prime the subset relation count is bounded by the whole-list count. The exceptional probability of too few nonzero sign orbits, even multiplied by Y+b f log b, tends to zero. Add <=sqrt(b) small primes and O(f+1) bad primes. The total expected number of distinct split factors of the reduced norm M_norm up to Y or selected at any size is O(sqrt(b) f log b + h log b)=b^(1/2+o(1)).

Markov gives all but o(1) mass with at most b^(3/4) such factors. For any fixed attained label the support ambiguity costs exp(o(b)), as in the fixed-order proof. On each fixed support the reduced norm is fixed, with log M_norm<=b f log b+O_D(log b). Its small/selected split factors contribute exp(O(b^(3/4) log b)) to the Gaussian representation bound. Its remaining split factors >Y have total exponent <=(b f log b+O_D(log b))/log Y=O(b f/h)=o(b), so contribute exp(o(b)) as well. Each actual distance label therefore has exp(o(b)) good attained vectors, uniformly in the phase choices. This proves log K=log V+o(b). The ordered-pair sampling proof uses the same good-factor statement and the same odd-transition multiplicity bound 2n 2^(-b/2+o(b)); intersecting with arbitrary fixed-positive-density masks gives the claimed K' bound.

## Review

Unlike the fixed-h version this proof does not take an iterated limit or treat an h-dependent hidden constant as harmless. It uses the absolute-constant finite-field Halasz theorem, the explicit choice M=t/(100h), the above elementary tuple-count bounds, and the cutoff Y=b^(h/2) rather than b^(h+1/2). The factor-incidence bounds and discarded-slot sizes are explicit in h and f. The norm symbol M_norm is distinct from the Halasz auxiliary parameter M. We have retained the positive-density conclusion but not asserted it for vanishing-density masks. The new height range still does not handle unrestricted widely separated blocks with log P on the order of b(log b)^2 or larger. Same-worker ordinary review only.

## Explicit constant-height corollary for the two concrete alphabets

For zigzag and the 36-point transported seeds, one may also take log P <= lambda b(log b)^2, for fixed lambda>0, and h=floor(log b/16). All logarithms here are natural. The same proof yields

  K >= V * 2^(-32 lambda b-o(b)),
  K' >= n * 2^((1/2-32 lambda)b-o(b)).

In particular all lambda<1/64 are excluded even for fixed-positive-density submasks. Details on constants: the retained nonzero list can have at least b/2 entries with exponential probability, since both sampling laws have zero probability <=1/6 and at least 3b/4-o(b) slots meet the height and private-prime thresholds. Outside the bad primes at most b/4 retained normalized group norms vanish, and discarding one extra group leaves t>=b/5 for large b. Thus the nontrivial relation term is O(h^(3/2)(f+1) 5^(2h)/sqrt(b)) = o(1), since 2 log(5)/16<1/2 and f=O(log b). The trivial term still tends to zero because log(h+1)=o(log b). The number of small/selected factors is at most b^(3/4) outside o(1) mass, by the same expectation estimate. The large-factor exponent bound is now <=32 lambda b+o(b), rather than o(b); this gives the displayed quantitative lower bounds. The statement at lambda=1/64 only yields a subexponential lower factor and is insufficient for the root-scale exclusion. No claim of optimality for this numerical constant.
