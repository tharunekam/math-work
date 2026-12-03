# Exact obstruction to the two-chain derivative strengthening

This is a counterexample to an auxiliary sufficient statement, **not** to
the original MO121687 coefficient conjecture.

Let n >= 7, m=2n-2, and let F be the original rational polynomial. Put

`Q = (partial_a F - partial_b F)/(a-b)`

and substitute `a=z+u`, `b=z+u+v`, and the other n-2 variables as
`z`, `z+w_1`, ..., `z+w_1+...+w_(n-3)`.

The coefficient of

`z^4 u^n v^n product_j w_j^(2n+2)`

in the scaled quotient `2^n n^m Q` is exactly

`-n^m choose(2n+2,n+1) (n-1)(n+1)(n+2)/2 < 0`.

## Independent derivation

Let H denote F after the displayed substitution. The chain rule gives

`Q = (2 partial_v H - partial_u H)/v`.

The desired coefficient is therefore `2(n+2) A - (n+1) B`, where A is the
H coefficient with `(u,v)=(n,n+2)` and B has `(u,v)=(n+1,n+1)`; in both
cases the z exponent is 4 and all w exponents are 2n+2.

First consider the unnormalized left side `(sum x_i^n)^m`. The pair branch
must supply degree 2n+2 and therefore needs at least 3 of its m summands.
The other branch must supply degree `(n-3)(2n+2)` and needs at least
`ceil((n-3)(2n+2)/n)=2n-4` summands when n>=7. Their total requirement is
2n-1>m, so both left-side coefficients vanish.

For the unnormalized right side, a proper subset S of size s gives exponent
`l=2(n-1-s)` outside S and `l+2n` on S. The full subset duplicates the
uniform monomial of exponent m and makes no contribution here.

Any contributing term must select b because its v degree is at least n+1,
and if b were unselected then its exponent l would force
`s <= (n-3)/2`. The selected count among the other n-3 chain variables is
then at most s; their total degree is at most
`(n-3)l+2ns`, which is less than `(n-3)(2n+2)` for these s and n>=7.

Once b is selected, at most s-1 other-chain variables can be selected. Their
total exponent is bounded above by

`(n-3)l+2n(s-1) = (n-3)(2n+2)+6(s-n+2)`.

Consequently s>=n-2. The case s=n-1 is impossible: the largest other-chain
variable has exponent at most 2n, less than its own w exponent 2n+2. Hence
s=n-2, and equality in the degree bound forces every other-chain variable
to be selected, with neither a nor the distinguished root z selected.
There is exactly one contributing subset. Its original monomial is

`z^2 a^2 b^(2n+2) product_j c_j^(2n+2)`.

The coefficient of the specified w powers in the last product is 1 by
successive extraction from the last chain variable. Writing
`C=choose(2n+2,n+1)`, direct binomial extraction in a,b gives

`A_R=choose(2n+2,n+2) choose(n+2,n)=C (n+1)^2/2`,

`B_R=choose(2n+2,n+1) choose(n+3,n+1)=C (n+2)(n+3)/2`.

Thus the unnormalized right-side quotient coefficient is

`2(n+2)A_R-(n+1)B_R=C (n-1)(n+1)(n+2)/2`.

Subtracting it with scale n^m proves the claimed negative coefficient.

## Explicit n=7 independent receipt

Direct enumeration of all 128 right-side subsets, separate from the branch
dynamic program, gives exactly one nonzero term in each coefficient:

* selected mask 124 for variable order `(z,a,b,c_1,c_2,c_3,c_4)`;
* exponent vector `(2,2,16,16,16,16,16)`;
* `A_R=411840`, `B_R=579150`;
* `18 A_R-8 B_R=2779920`;
* scaled quotient coefficient `-38477671115803920`.

The branch dynamic program in `pairshift_dp.py` gives the identical value.
The family also agrees with the exact search receipts at n=8,10,12,16,20 in
`pairshift-balanced-search.jsonl`. These certificates use integer arithmetic.

## Why this does not disprove the original conjecture

The two chains leave the relative order of a,b and the c_j unspecified.
Substituting one full ordered chain combines additional coefficients that
may offset the displayed negative one. Only the full ordered-chain
polynomial is the target of MO121687.
