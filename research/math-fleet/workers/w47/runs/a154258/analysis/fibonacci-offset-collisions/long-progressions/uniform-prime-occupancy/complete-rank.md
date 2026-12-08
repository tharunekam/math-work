# Complete leading-coefficient ranking for arbitrary progression spacing

For the true prime occupancy coefficient c_d from spacing-dependent-bound.md, **the only positive steps with c_d>1/18 are 1 through 9, 11 and 12**. In decreasing order:

|Steps|Exact coefficient|
|---|---:|
|1|4/9|
|2|2/9|
|3, 4|1/6|
|8|7/72|
|5|4/45|
|6, 7|1/12|
|12|5/72|
|11|1/15|
|9|1/16|

All other steps have c_d≤1/18, including arbitrarily large odd primes and prime powers. Step 21 attains 1/18. Uniformly for every such remaining d and every integer start, occupancy is ≤(1/18)(log_φ L)²+O(log(2L)), with an absolute error constant. Consequently the sharp coefficient among **all d≥13** is 1/18. Each listed fixed d attains its coefficient with genuine occurrences of any chosen odd prime after translating a maximizing offset progression.

## Complete finite covering of the infinite set of steps

Use the stride-three ordinary coordinate vectors w_i of sharp-step-regimes.md (recurrence coefficient 4). For each four indices from 24 compute the gcd of the three 2×2 minors of the three differences from the first row. All 10,626 gcds are nonzero. Their combined set of prime factors is exactly {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 41, 47, 53, 61, 89, 199, 211, 421, 5779, 9901}. A prime outside this set permits at most three equal Fibonacci residues in each such block of 24, by the adjugate argument. The initial pair on a stride-three subsequence is nonzero modulo every odd prime. This gives at most (3/24)(M/3)+O(1) ordinary choices in any prescribed index residue for each t. The eight eligible residue pairs and N/3 squared choices then give coefficient (8/9)(3/24)(1/2)=1/18, uniformly for every step divisible by any outside prime, directly at the step's own scale.

For the finite exceptional-prime list, exact Pisano counting leaves just 2,3,5,7,11 above 1/18. For a fixed modulus q, the periodic upper bound and coefficient still apply whenever the progression step is a multiple of q: apply its residue restrictions in the near rectangle of widths M≤log_φ L+O(1), N≤(1/2)log_φ L+O(1) determined by the actual step. The error then depends only on q. This is stronger than substituting a dilated progression into a bound stated for q.

Finally enumerate integers made of the five remaining primes in nondecreasing prime order. A modulus with coefficient ≤1/18 eliminates all of its multiples by the preceding fixed-modulus argument. Exactly eleven moduli survive and 32 terminal moduli close the entire search. All terminal moduli are ≤132. The attached generator uses integer recurrences, full residue counts and integer comparison of rational coefficients. All constants in the resulting upper bound are uniform since the exceptional-prime and terminal lists are finite. The fixed-step lower bound, including its O(log L) bound for true duplicate shifts, is proved in spacing-dependent-bound.md.