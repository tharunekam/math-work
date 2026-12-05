# MO 121687 — sharp monotonicity on the closed orthant

This is a paper-level supplement to the already accepted coefficient theorem and W66's positive-orthant result, not a new catalog claim, replacement proof, or assertion of independent community confirmation. It deliberately lives on a separate branch from the active W66 recovery and W106 Erdős 687 work.

Inputs: [registered statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/mo-121687.lean), [existing accepted proof](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-121687.lean), [public credit](https://lefttosolve.com/r/11274#proofs/mo-121687.lean), and W66 checkpoint `0b68b51d77fee8d56de36308f7c756ae15cfa906`. Use the coefficient nonnegativity of the accepted theorem. The paper's new conclusion is the exact equality/strictness classification including zeros, not merely positivity in the interior.

## Theorem

Let n >= 3, m = 2n-2, D = nm, and x_i = y_1+...+y_i. Write g for the polynomial in the registered problem. On the entire closed nonnegative orthant:

* g(y) = 0 if and only if y_2 = ... = y_n = 0.
* For any strictly positive increment h, g(y+h e_j) > g(y) whenever j >= 2, even when every other coordinate is zero.
* For j = 1, g(y+h e_1) > g(y) if and only if at least one of y_2,...,y_n is positive; otherwise both values are zero.

The following explicit lower bounds hold. For j>=2 set r = n-j+1 and
```
c_r = (r/n)^m - (if r=n-1 then 2^(-n) else 0).
```
Then
```
g(y+h e_j)-g(y) >= c_r ((y_j+h)^D-y_j^D) > 0.
```
For j=1,
```
g(y+h e_1)-g(y) >=
  ((y_1+h)^(D-2)-y_1^(D-2))
  * (n-2)/2 * sum_{j=2}^n (j-1)(n-j+1)y_j^2.
```

## Proof

The polynomial is homogeneous of degree D. All its monomials have nonnegative coefficients by the already accepted result; hence each monomial is nondecreasing on the closed orthant. A positive coefficient of an appropriate pure or mixed monomial gives a lower bound for the total difference.

For j>=2, evaluate g at y=e_j: exactly r of the prefix sums are 1, and the other n-r are 0. The first term is (r/n)^m. If at least two prefix sums are zero, one of the factors in the second term vanishes: its own prefix sum is zero, and its product over other indices contains another zero. If exactly one is zero, every factor equals 1/2. Thus g(e_j)=c_r; homogeneity identifies this as the coefficient of y_j^D.

It is positive for r<n-1. For r=n-1 and n=3, (2/3)^4=16/81>1/8. For n>=4, with k=n-1,
```
(1+1/k)^k <= sum_{l=0}^k 1/l! < 3,
```
where for l>=2, 1/l! <= 1/2^(l-1), and the finite geometric tail sums to less than 1. Taking reciprocal squares gives ((n-1)/n)^(2n-2)>1/9>2^(-n). Hence c_r>0 in every case, proving the first increment bound.

For the first coordinate, it suffices to identify the coefficient of y_1^(D-2)y_j^2 for every j>=2. Here is a direct two-variable computation, independently avoiding the covariance shorthand in the previous W66 paper. Set y_1=1, y_j=s and the other increments to zero. There are n-r low prefix sums 1 and r high prefix sums 1+s. Homogeneity guarantees that the coefficient of s^2 is precisely the desired mixed coefficient.

The first term is [1+(r/n)((1+s)^n-1)]^m, with coefficient of s^2
```
A2 = m*r*(n-1)/2 + binom(m,2)*r^2.
```
The second term is L(s)^(n-r) H(s)^r, where
```
L(s) = (1+(1+s)^(2r))/2,
H(s) = ((1+s)^m+(1+s)^(2r-2))/2.
```
Their constant terms are 1; linear coefficients are a=r and b=n+r-2, respectively. The coefficient of s^2 in the product is
```
B2 = ((n-r)*binom(2r,2)+r*(binom(m,2)+binom(2r-2,2)))/2
   + binom(n-r,2)*a^2 + binom(r,2)*b^2 + r*(n-r)*a*b.
```
Substituting m=2n-2 and expanding binom(q,2)=q(q-1)/2 gives
```
A2-B2 = (n-2)*r*(n-r)/2 > 0.
```
As r=n-j+1, this is exactly (n-2)(j-1)(n-j+1)/2. Retaining all these mixed monomials and dropping the other nonnegative differences proves the claimed first-coordinate bound. When some later coordinate is positive, the sum is positive and the first power difference is positive, even if y_1=0. When every later coordinate vanishes, all prefix sums equal y_1 and both terms of g equal y_1^D, so g is identically zero on that axis.

Finally, at a point with some y_j>0 for j>=2 the pure monomial c_r y_j^D already gives g(y)>0. This proves the complete zero-set classification and all strictness assertions.

## Exact arithmetic check

Executed locally using Python's standard library, with exact fractions, not floating point:
```python
from fractions import Fraction as F
from math import comb
count=0
for n in range(3,101):
    m=2*n-2
    for r in range(1,n):
        A2=F(m*r*(n-1),2)+comb(m,2)*r*r
        a,b=r,n+r-2
        B2=F((n-r)*comb(2*r,2)+r*(comb(m,2)+comb(2*r-2,2)),2)
        B2+=comb(n-r,2)*a*a+comb(r,2)*b*b+r*(n-r)*a*b
        assert A2-B2==F((n-2)*r*(n-r),2)
        assert F(r,n)**m-(F(1,2)**n if r==n-1 else 0)>0
        count+=1
print(count)
```
All 4,949 cases passed. The universal proof above is separate from this finite check.

## Disposition

No new upstream filing or claim. Existing public credit and active recovery remain unchanged. This strengthens the original positive-orthant monotonicity conclusion to a complete closed-orthant classification; it has not been checked in Lean. The pinned local Lean toolchain is absent and the live signed-priority API could not be read, so no new target was eligible for an atomic claim in this session. A future formalization can use the existing binary-axis lemma plus a two-variable specialization of the accepted polynomial and a coefficient-sum comparison allowing zero coordinates. Do not treat this paper note as an accepted checker receipt.
