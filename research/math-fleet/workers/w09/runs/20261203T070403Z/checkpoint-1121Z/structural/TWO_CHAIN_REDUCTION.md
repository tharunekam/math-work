# A sufficient two-chain divided-derivative theorem: hypothesis disproved

This is a rigorous conditional reduction of the full MO121687 conjecture,
but its two-chain coefficient hypothesis is **false for every n >= 7**.
It therefore does not prove the original conjecture. See
`two-chain-counterexample.md` for an exact infinite family of counterexamples.
The narrower adjacent divided-derivative claim after imposing one complete
relative ordering is a different statement and remains under investigation.
The scalar base is handled independently in
`../combinatorial/scalar-base-proof.md` (and its finite receipts).

## Definitions and exact quotient identity

Let n >= 4, m=2n-2, D=nm, and write F for the original rational homogeneous
polynomial of degree D. Select two variables a,b; let the remaining n-2
variables be c_0,...,c_(n-3). Define

* t=ab;
* P=product(c_i);
* T=a^n+b^n+sum(c_i^n);
* h_r(a,b)=sum_(j=0)^r a^j b^(r-j);
* H(q)=product_i (c_i^m+q product_(j != i)c_j^2);
* B=t^m+P^2(a^(2n)+b^(2n))+t^2 P^4.

The unscaled product on the right of F is exactly B H(t^2).
The symmetric divided derivative is the polynomial

Q=(partial_a F-partial_b F)/(a-b).

Since (partial_a-partial_b)t/(a-b)=-1 and
(partial_a-partial_b)(a^r+b^r)/(a-b)=r h_(r-2), direct differentiation gives

`Q = (mn/n^m) h_(n-2) T^(m-1)
  + 2^(-n) [(m t^(m-1)+2tP^4)H(t^2)+2t B H'(t^2)]
  - 2^(-n) 2n P^2 h_m H(t^2)`.

Every explicitly displayed block except the last has nonnegative ordinary
coefficients. The additional exact identity

`h_m=(a^n+b^n)h_(n-2)+t^(n-1)`

may be useful for comparing that last block with the others.

## Remaining sufficient statement

Substitute

`a=z+u`, `b=z+u+v`, `c_0=z`,

and

`c_j=z+w_1+...+w_j` for j=1,...,n-3.

**Disproved two-chain quotient conjecture:** every coefficient of the resulting Q is
nonnegative, for all n>=4.

The two chains are allowed to overlap or interleave arbitrarily in size; the
coefficient condition is stronger than simply evaluating on an ordered full
chain. It suffices for the original target because in the application both
chains arise by removing two entries from one ordered list.

### Why a weaker statement failed

If each c_j is instead z+w_j with independent nonnegative offsets, the
coefficient claim is false already at n=5: there are 224 negative coefficients.
For example the coefficient of z^8 u^10 w_1^10 w_2^10 (v-exponent zero) in
the integer-scaled quotient 2^n n^m Q is -1719507190500.

Sorting the remaining offsets repairs every coefficient in n=5: the two-chain
polynomial has 92130 nonzero coefficients, all nonnegative. The n=4 instance
has 1916, all nonnegative. These are exact finite checks, not a general proof.

## Proof that the quotient conjecture plus the scalar base implies MO121687

Let 0 <= u_1 <= ... <= u_k coefficientwise, where k=n-1, and put
mu=(u_1+...+u_k)/k. Define

`p_i(t)=(1-t)u_i+t mu`, 0<=t<=1,

and

`G(t)=F(z,z+p_1(t),...,z+p_k(t))`.

The elementary identity for any numbers p_i and g_i is

`sum_(i<j) (p_i-p_j)(g_i-g_j)
 = k sum_i (p_i-mean(p))g_i`.

Applying it to the derivatives of F gives

`-G'(t) = (1-t)/k * sum_(i<j) (u_i-u_j)^2 Q_ij(p(t))`.

Here Q_ij has the distinguished minimum variable z and the selected pair
z+p_i,z+p_j. The selected-pair offsets are

`u=(1-t)u_i+t mu`, `v=(1-t)(u_j-u_i)`.

The remaining offsets are still ordered. Their first offset and every
successive difference are nonnegative linear combinations of t and 1-t with
coefficientwise nonnegative polynomial coefficients. Therefore the two-chain
quotient hypothesis implies that every coefficient of Q_ij(p(t)) has an
expression as a nonnegative rational linear combination of terms

`t^r (1-t)^s`.

The same is true after multiplying by (1-t)(u_i-u_j)^2/k. Integrating from
0 to 1 preserves coefficientwise nonnegativity: each basis term has integral

`r! s! / (r+s+1)! >= 0`.

Consequently

`F(z,z+u_1,...,z+u_k) - F(z,z+mu,...,z+mu)`

has nonnegative coefficients. The endpoint-base lemma establishes
coefficientwise nonnegativity of F(z,z+w,...,z+w) for every n>=4. Substituting
w=mu preserves that property. Taking u_i to be the remaining cumulative
sums proves the full target. The n=3 target is already an explicit positive
expansion in the existing upstream reduction.

No limiting argument or choice of real coefficients is needed: the displayed
integration can be read as a rational linear functional on the Bernstein
basis, with the stated factorial value.

## Efficient exact coefficient audit

Let H(z,u,v,w)=F(z,z+u,z+u+v,z+w_1,...,z+w_1+...+w_(n-3)).
The chain rule gives

`Q=(2 partial_v H-partial_u H)/v`.

Thus for a target monomial with u-exponent p and v-exponent q,

`[z^r u^p v^q w^beta] Q
 =2(q+2)[z^r u^p v^(q+2) w^beta] H
 -(p+1)[z^r u^(p+1) v^(q+1) w^beta] H`.

`pairshift_dp.py` computes the two coefficients by exact branch-prefix dynamic
programming. It was independently compared against every nonzero symbolic
coefficient at n=3 and n=4 and 200 seeded symbolic coefficients at n=5.
Receipts are in `pairshift-dp-validation.jsonl`.
