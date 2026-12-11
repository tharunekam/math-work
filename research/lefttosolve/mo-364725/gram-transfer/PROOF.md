# Gram determinant bound for exact physical transfers; common 2/3 basis through rank 20

Independent supporting research, extending the earlier exact transfer rank-five, cut-twelve and binary-rank-four work (9b43918fc2b1b836506e0b12c88e5d7200d60338, fd413fa8b345787ab72ac8eaca76716d72d66e12, a73f3fa884e103c8daf19e14d13a97135c9db11c). This is not a principal lease, registered full proof, or stock Lean acceptance.

## A determinant lemma in every order

Let B be a nonsingular n by n integer matrix with entries and all 2-minors in {0,1,-1}. Then

    det(B)^2 <= (n+1)^(n+1) / 4^n.

For n=1 this is immediate. For n>=2, let s_i and d_j be the row and column support sizes, T their common total, and G=B B^t. For any pair of rows, all signed products on their common support are equal: two opposite products would give a 2-minor of magnitude two. Thus the absolute off-diagonal Gram entries equal the overlap counts c_ik. By Cauchy-Schwarz,

    tr(G)=T,
    tr(G^2)=sum_i s_i^2 + sum_{i != k} c_ik^2
       >= T^2/n + (T^2/n - T)^2/(n(n-1)) = S.

Indeed sum_{i != k} c_ik=sum_j d_j(d_j-1)>=T^2/n-T>=0 since each row is nonzero. The off-diagonal sum here is ordered.

We use the following elementary eigenvalue optimization. For positive eigenvalues with sum T and sum of squares at least S>=T^2/n, their product is at most the product of one large eigenvalue L and n-1 equal small eigenvalues m, with L+(n-1)m=T and L^2+(n-1)m^2=S. If S=T^2/n, this is AM-GM. Otherwise maximize the product on the compact nonnegative simplex with that second-moment inequality. The original positive eigenvalues provide a positive feasible product, so a maximizer is interior. The second-moment constraint is active: an inactive stationary point of the log product subject to the sum would have all coordinates equal. The two equality gradients are independent (the coordinates are not all equal). Lagrange multipliers give 1/x_i=mu+2 nu x_i, so there are exactly two distinct positive values a<b. Subtracting their equations yields 2 nu=-1/(ab). If b occurs twice, the tangent vector e_i-e_j on those coordinates lies in the tangent spaces of both equalities. The Hessian of the log-product Lagrangian along it is 2(1/(ab)-1/b^2)>0, contradicting the second-order necessary condition for a constrained maximum on the regular equality manifold. Thus b occurs once, proving the stated bound, including n=2.

Substitution of the displayed S gives L=T/n+sqrt((n-1)(S-T^2/n)/n)=T^2/n^2 and m=(T-L)/(n-1). With x=T/n^2, we conclude

    det(B)^2 <= n^2*x^2 * (n^2*x*(1-x)/(n-1))^(n-1).

The factor x^(n+1)*(1-x)^(n-1) is maximal on [0,1] at x=(n+1)/(2n), by differentiation (both endpoints give zero). Substitution proves the claimed determinant bound. This argument controls signed matrices directly; it does not assume that their signs can be switched to a binary matrix.

## Modular cut exclusion through transfer rank eighteen

If B is invertible and has binary rank a, its n rows have distinct nonzero binary supports. Equal supports would force proportional rows by the 2-minor condition. Hence a>=ceil(log2(n+1)). For ternary rank b, Smith normal form gives divisibility of det(B) by 2^(n-a)*3^(n-b). When a+b<n the smallest possible divisor with a fixed is 2^(n-a)*3^(a+1). The determinant bound above excludes every such pair for n<=18. For n=19 the only pairs not excluded by this arithmetic are (5,13),(6,12); for n=20 they are (5,13),(5,14),(6,13),(7,12). These lists describe necessary conditions, not constructions.

Now let A,D be literal restrictions of successive signed simplex boundaries on the same middle labels, with im D=ker A integrally. Partition middle labels into U,V, and write L_U=im A_U, L_V=im A_V, L=im A. The transfer N=A_U D_U has image W=L_U intersect L_V: inclusion follows from AD=0, and subtracting two representations of a common element and lifting through D proves the reverse inclusion.

The entries of N are 0,+/-1: each lower/upper pair has at most two intermediate terms of opposite signs, and AD=0. In any nonzero rectangle of N, the two distinct upper faces meet in exactly one middle face T containing the two distinct lower faces. All four terms use the same common T, and each pair has exactly one intermediate on side U. Thus every rectangle entry is A[r,T]D[T,h] times the same sign determined by the side of T, and its determinant is zero. All other 2-minors have magnitude at most one. Consequently every nonsingular square restriction of N satisfies the determinant lemma.

Put w=rank W, a_p=rank(N mod p) in ambient coordinates. A nonsingular w-square has binary rank at most a_2 and ternary rank at most a_3. It obeys the same divisibility with those ambient ranks and the same bound a_2>=ceil(log2(w+1)). Therefore a_2+a_3>=w for every w<=18. For w=19,20 a failed inequality forces the corresponding pairs listed above, in particular a_3>=12.

## Common physical binary/ternary basis through rank twenty

Write r=rank L, u=rank L_U, v=rank L_V, w=u+v-r. Let b,c denote the ranks of U in L/2L and V in L/3L, and d2=u-b, d3=v-c. The exact lattice sequence W -> L_U direct sum L_V -> L, with diagonal first map (one sign reversed), splits over Z since L is free. Reduction modulo p shows that the defect of U in L/pL is w minus the rank of the image of W in L_V/pL_V, and symmetrically for V. The intrinsic ranks dominate the respective ambient ranks of N by factorization of the ambient reduction. Thus d2<=w-a_2 and d3<=w-a_3.

A failed two-matroid cut b+c<r implies d2+d3>w and hence a_2+a_3<w. For r<=20 we have w<=r, so only w=19 or 20 remain. The arithmetic implies a_3>=12, and d2>w-d3>=a_3, hence d2>=13. Consequently b=u-d2<=20-13=7. But the prior physical small-minor bound rules this out: select a nonsingular physical (b+3)-square of A_U, possible since u>=b+13. Its binary rank is at most b (ambient reduction factors through L/2L), so its determinant is divisible by eight. Its order is at most ten, where every actual simplex-boundary minor has magnitude at most four by the earlier all-ground order-ten result used in EXACT-COMMON-BASIS-EIGHTEEN.md. Contradiction.

Every cut therefore satisfies b+c>=r when r<=20; the finite matroid intersection theorem yields the same r labeled actual columns as a basis of L/2L and L/3L. No saturation assumption on L is needed. This strengthens the earlier rank-eighteen common-basis theorem. It does NOT assert an integral basis or a unit minor, and does not close MO-364725. The previous exact all-grade integral rank-fifteen theorem and grade-specific rank-sixteen work retain their own hypotheses and status.

## Exact arithmetic replay

Run the following Python 3 code; it uses only integer comparisons, without floating-point square roots. The inequalities and the two residual rank-pair lists were independently executed with exit status 0.

```python
def possible(n):
    return [(a,b) for a in range(n.bit_length(),n+1)
            for b in range(n+1) if a+b<n
            and 4**n*2**(2*(n-a))*3**(2*(n-b)) <= (n+1)**(n+1)]

for n in range(1,19):
    assert possible(n)==[], (n,possible(n))
assert possible(19)==[(5,13),(6,12)]
assert possible(20)==[(5,13),(5,14),(6,13),(7,12)]
assert all(b>=12 for n in (19,20) for a,b in possible(n))
assert 20-(12+1)+3<=10
print("PASS: ranks 1--18 safe; rank 19/20 residual cuts exclude by physical order-ten bound")
```

Prior historical witness retained: 84333f09e8ed2edbd323e69c974ea834efdc4138 (rank-twelve counterexample, strict Lean witness 47540822662); 0744ecae5b854363f8b45174c57aadcacc31abf2 (exact rank fifteen); 8c4613758169299773c8d467134efbb1446bcadc and 804ecfa93d5ad625b83a589999bf5a7de533caa3 (rank sixteen); eff3fa89e0637cbcaf576640b0dc51ddb7d6cc5e (marked initial lattice, strict run 47538492985). This supporting proof is mathematical, with exact arithmetic replay only. It has not been formalized in stock Lean. No publication or principal ownership is claimed. The branch is an isolated support branch based on a73f3fa884e103c8daf19e14d13a97135c9db11c.
