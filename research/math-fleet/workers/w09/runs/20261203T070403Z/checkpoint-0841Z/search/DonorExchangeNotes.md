# Minimum-translation exchange analysis

Write `K=2n-2`, `D=nK`, and translate
`x=(z,z+u_1,...,z+u_(n-1))` in the original normalized polynomial.
For a residual exponent vector beta, the z exponent is `D-sum(beta)`.
Let `L_beta` and `R_beta` denote the corresponding normalized left and right
coefficients before subtraction.

## A simple donor monotonicity rule is false

It is tempting to assume `R_beta/L_beta` decreases when beta is made more
majorized by a one-unit transfer. This fails even when both shapes are deficits.

For n=4 and residual degree 5:

| Shape | L coefficient | R coefficient | R/L |
|---|---:|---:|---:|
| (2,2,1) | 990 | 1116 | 62/55 |
| (3,1,1) | 780 | 892 | 223/195 |

The second shape majorizes the first, but its ratio is larger by `7/429`.
Both differences are negative: -126 and -112. These are minimum-translation
coefficients, not cumulative-Y coefficients; this is not a counterexample to
the target. It only rules out this particular donor-selection theorem.

`donor_ratio.py` and `donor-ratio-results.json` reproduce exact transfer
obstructions. For n=5, `(2,2,1,1) -> (3,1,1,1)` also increases the ratio.

## Fixed-support formulas without symbolic expansion of F

For `b,r>=0`, define

`a(n,b,r)=[t^b] ((1+t)^n-1)^r`.

This is a nonnegative integer and also equals the finite difference

`sum_(j=0)^r (-1)^(r-j)*choose(r,j)*choose(n*j,b)`.

The identity

`choose(n*C,b)=sum_r choose(C,r)*a(n,b,r)`

comes by expanding `(1+t)^(nC)=(1+((1+t)^n-1))^C`.

If `(C_0,...,C_(n-1))` is multinomial with K trials and equal probabilities,
its mixed falling-factorial moments give the exact formula

`L_beta = sum_(r_1,...,r_l) (K)_(R)/n^R * product_i a(n,beta_i,r_i)/r_i!`,

where `R=sum r_i` and l is the number of specified residual coordinates.
Thus fixed-support coefficients have explicit rational-polynomial formulas in
n; no summation over n-dimensional compositions is required.

For the RHS, let `B_i` be independent fair Bernoulli variables and `T=sum B_i`.
The original exponent vector is

`e_i=K+2n*B_i-2T`.

This formula also handles the all-zero and all-one subsets. Consequently

`R_beta=E product_i choose(e_i,beta_i)`.

For l specified coordinates, split `T=sum_(i<=l) B_i + V`, where
`V~Binomial(n-l,1/2)`. Its moments are

`E V^j=sum_(r=0)^j Stirling2(j,r)*(n-l)_(r)/2^r`.

Only `2^l` assignments and moments up to `sum(beta)` are needed to derive an
exact formula valid for all n>=l+1. This is implemented in
`fixed_support_formula.py` and independently compared against the integer
minimum-translation evaluator in `fixed-support-validation.json`.

For example the first nonzero layer is recovered:

`L_(2)-R_(2)=(n-1)(n-2)/2`,

`L_(1,1)-R_(1,1)=2-n`.

The degree-5 expressions for `(2,2,1)`, `(3,1,1)`, `(3,2)`, `(4,1)`, and `(5)`
are saved in `fixed-support-formulas.json`. They provide explicit local data for
designing richer donor rules. They do not establish the full minimum-translation
Muirhead cone certificate for general n.
