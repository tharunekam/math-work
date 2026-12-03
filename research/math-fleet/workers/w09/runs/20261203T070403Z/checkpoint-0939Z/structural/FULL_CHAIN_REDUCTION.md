# Full-order adjacent-derivative and contraction reductions

These are rigorous conditional reductions. The uniform sign hypotheses are
**unproved**. They are strictly different from the disproved two-chain
hypothesis in `two-chain-counterexample.md`.

Let F be the original degree-D polynomial, D=2n(n-1), and set

`x_i=y_0+...+y_i` for i=0,...,n-1, `G(y)=F(x(y))`.

Write c_m for any coefficient of G, with one fixed common positive scaling
if desired. For 0<=k<=n-2 define the polynomial

`Q_k=(partial_(x_(k+1))F-partial_(x_k)F)/(x_(k+1)-x_k)`.

The quotient is a polynomial because F is symmetric in the selected pair.
The full ordered substitution makes its denominator exactly y_(k+1).

## Exact three-coefficient formula

The chain rule gives

`Q_k(prefix y) = (2 partial_(y_(k+1))G
                 -partial_(y_k)G-partial_(y_(k+2))G)/y_(k+1)`,

omitting the last derivative when k=n-2. Hence, for |m|=D-2,

`[y^m]Q_k = 2(m_(k+1)+2)c_(m+2e_(k+1))
 -(m_k+1)c_(m+e_k+e_(k+1))
 -(m_(k+2)+1)c_(m+e_(k+1)+e_(k+2))`.

`fullchain_quotient.py` evaluates this identity using the independent exact
original coefficient evaluator in `../search/exact_coefficients.py`.

## Only pairs above the fixed minimum suffice

Put r=n-1 and u_i=x_i-x_0 for i=1,...,r, with mean mu. Let g_i be partial_i F.
The mean-contraction directional derivative is

`K=sum_(i=1)^r (u_i-mu)g_i`.

For any numbers u_i and g_i,

`K=(1/r) sum_(i<j)(u_j-u_i)(g_j-g_i)`.

Telescoping each gradient difference gives the exact identity

`K=(1/r) sum_(k=1)^(n-2) y_(k+1) Q_k
                 sum_(1<=i<=k<j<=n-1)(u_j-u_i)`.

Every displayed factor outside Q_k has nonnegative full-chain coefficients.
Consequently coefficientwise nonnegativity of all Q_k for k>=1 implies
coefficientwise nonnegativity of K. No pair involving the minimum is needed.

## The summed operator is a weaker sufficient hypothesis

In the cumulative variables,

`K=sum_(j>=1)y_j partial_(y_j)G-mu partial_(y_1)G`,

`mu=(1/(n-1))sum_(j>=1)(n-j)y_j`.

At a degree-D exponent vector m, this gives

`(n-1)[y^m]K=(n-1)(sum_(j>=2)m_j)c_m
 -(m_1+1)sum_(j>=2,m_j>0)(n-j)c_(m+e_1-e_j)`.

Suppose all coefficients of K are nonnegative. Induct on
`s=sum_(j>=2)m_j`. If s>0, the identity bounds c_m below by a nonnegative
weighted sum of coefficients with s reduced by one. The base s=0 is precisely
the one-low/rest-equal scalar specialization, proved independently in
`../combinatorial/scalar-base-proof.md` for n>=4. Thus this summed-operator
condition implies every coefficient of G is nonnegative. The n=3 case can be
handled by its existing direct expansion.

This coefficient induction avoids integration and is weaker than positivity
of each individual Q_k. The implication does not reverse automatically.

## A stronger version would remove the scalar base

If full-chain Q_k is coefficientwise nonnegative also for k=0, contract all
n original variables toward their common mean. The analogous operator is

`K_all=sum_(j>=1)y_j partial_(y_j)G
       -(1/n)sum_(j>=1)(n-j)y_j partial_(y_0)G`.

Its coefficient formula is

`n[y^m]K_all=n(sum_(j>=1)m_j)c_m
 -(m_0+1)sum_(j>=1,m_j>0)(n-j)c_(m+e_0-e_j)`.

Induction on all nonconstant gap degrees then has base G(y_0,0,...,0)=0,
since F vanishes when all inputs are equal. This stronger version is also
unproved.

## A proved support region of adjacent-derivative positivity

The factored quotient identity in `TWO_CHAIN_REDUCTION.md` has one potentially
negative block in F's quotient: the negative of

`2n P^2 h_(2n-2)(a,b) H((ab)^2)`

up to a positive rational factor. All remaining blocks have nonnegative
coefficients under any substitution by positive-coefficient linear forms.
For the adjacent pair a=x_k,b=x_(k+1), all k lower remaining inputs involve
only y_0,...,y_(k+1). Their squares in P^2 contribute prefix degree 2k,
and h contributes 2n-2. Each lower-input H factor has prefix degree at least
`min(2n-2,2k+2)`; each upper-input H factor has prefix degree at least zero.
Therefore the potentially negative block has prefix degree at least

`B_(n,k)=2n-2+2k+k*min(2n-2,2k+2)`.

Every coefficient of full-chain Q_k whose total exponent in
y_0,...,y_(k+1) is less than B_(n,k) is nonnegative, for every n>=3.
This is a direct support argument, not a numerical conjecture. For k=0 the
bound is 2n-2; for k=n-2 it is D-2 and hence says nothing beyond the support
constraint. For k=1 it is 2n+4 when n>=4.

## Exact finite evidence and its limits

* n=3: all 66 degree-D-2 positions, every adjacent pair, are nonnegative.
* n=4: all 2300 positions, every adjacent pair, are nonnegative.
* n=5: all 111930 positions, every adjacent pair, are nonnegative.
* The two-chain obstruction image `(4,...,n,n,...,(2n+2),...)` is positive at
  every upper adjacent-pair position for n=7,8,10,12.
* The focused slice with all other gaps of exponent 2n+2, y_0 exponent in
  {0,2,4,6,8}, all allocations of the remaining degree between the adjacent
  pair gaps, and every upper adjacent-pair position is positive at n=7,8,12
  (2135 exact coefficient checks in total).

Receipts: `fullchain-small-exhaustive.json`, `fullchain-n5-exhaustive.json`,
`fullchain-focused-family.jsonl`, and `fullchain-obstruction-slice.json`.
None of these checks proves the uniform derivative or summed-operator claim.
