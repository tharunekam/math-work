# An exact cyclic/anticyclic square certificate for sum and difference incidence

Status: complete ordinary proof and exact finite identity checks; not yet Lean
checked. This settles the previously numerical spectral bound for the unweighted
arithmetic operator. It does not settle the weighted quartic baseline inequality
or the Erdős 30 root.

## 1. Statement

Let `n >= 2` be even and let `f_ab` be real coefficients indexed by
`0 <= a < b < n`. Assume only

    sum_(a<b) f_ab = 0,
    sum_(a<b) (-1)^(a+b) f_ab = 0.

Put

    D_d = sum_(b-a=d) f_ab,
    S_s = sum_(a+b=s) f_ab,
    ||f||^2 = sum_(a<b) f_ab^2.

Values outside the available difference/sum ranges are zero. Then

    sum_d D_d^2 + 2 sum_s S_s^2 <= n ||f||^2.             (1)

In particular the stacked ordinary difference/sum incidence operator B satisfies

    ||Bf||^2 <= sum_(a<b) (n - (b-a)/2) f_ab^2.           (2)

There is also a nonnegative penalty for variation within each difference class.
Both assumptions follow from the stronger color-specific zero vertex degrees
defining H_color in the quartic model. No smoothness, asymptotics, or probabilistic
independence is assumed.

## 2. Two families of matrix line projections

Embed f into a symmetric zero-diagonal n-by-n matrix F by F_ab=F_ba=f_ab.
Thus ||F||_F^2=2||f||^2. All following matrix inner products are ordinary real
entrywise inner products.

For d,s in {0,...,n-1}, define cyclic matrices

    R_d(a,b) = 1_(b-a = d mod n),
    J_s(a,b) = 1_(a+b = s mod n).

Within either family the matrices are orthogonal and have squared norm n.
The cross inner product is 2 when d and s have the same parity, and zero
otherwise: substituting b=a+d leaves 2a=s-d modulo n.

Write c_d=<F,R_d>, h_s=<F,J_s>, and define

    C_plus(F) = (1/n) sum_d c_d R_d,
    H_plus(F) = (1/n) sum_s h_s J_s.

These are the separate orthogonal projections onto the two line spaces. The
two assumptions on f say that the sums of c_d over the even and odd labels are
both zero, and the same is true of h_s. Consequently

    <C_plus(F), H_plus(F)> = 0.

Since <F,C_plus(F)>=||C_plus(F)||^2 and likewise for H_plus,

    ||F-C_plus(F)-H_plus(F)||^2
      = ||F||^2 - ||C_plus(F)||^2 - ||H_plus(F)||^2.       (3)

Now define anticyclic signed matrices, using integer equalities rather than
congruences on the right:

    A_d(a,b) = 1_(b-a=d) - 1_(b-a=d-n),
    K_s(a,b) = 1_(a+b=s) - 1_(a+b=s+n).

Each family is again orthogonal with squared norms n. Every cross inner product
<A_d,K_s> is zero. Here is a direct cancellation proof. Pair a supported cell
(a,b) with (a+n/2,b+n/2), reducing each coordinate modulo n. If the coordinate
reductions subtract n*w_a and n*w_b, the A sign changes by
(-1)^(w_b-w_a), while the K sign changes by (-1)^(1-w_a-w_b). Their product
changes by -1. This involution has no fixed cell. The same argument applies
when a label has no supported cells.

Thus the full collection of 2n anticyclic matrices is orthogonal. Define
C_minus and H_minus by the same projection formulas with A_d,K_s. We have

    ||F-C_minus(F)-H_minus(F)||^2
      = ||F||^2 - ||C_minus(F)||^2 - ||H_minus(F)||^2.     (4)

Unlike (3), equation (4) needs no constraints on F.

## 3. Exact square identity

Let R_plus and R_minus denote the two residual matrices in (3) and (4).
Symmetry and the zero diagonal give

    c_0 = 0,
    c_d = D_d + D_(n-d)                     (1<=d<n),
    <F,A_0> = 0,
    <F,A_d> = D_d - D_(n-d)                 (1<=d<n),
    h_s = 2(S_s + S_(s+n)),
    <F,K_s> = 2(S_s - S_(s+n)).

Adding the plus and minus squared coefficients cancels every wrap cross term.
Equations (3)-(4) yield the exact identity

    n||f||^2 - sum_d D_d^2 - 2 sum_s S_s^2
      = (n/4)(||R_plus||_F^2 + ||R_minus||_F^2).         (5)

This proves (1).

For reproducibility, a version valid WITHOUT either constraint is useful. Put
U=sum f_ab and V=sum (-1)^(a+b)f_ab, keeping the same residual definitions.
The cyclic projection cross inner product is 4(U^2+V^2)/n^2. Therefore

    4n [n||f||^2 - sum D_d^2 - 2 sum S_s^2]
      + 8(U^2+V^2)
      = ||n R_plus||_F^2 + ||n R_minus||_F^2.           (6)

All coefficients in (6) are integers when F has integer entries. The accompanying
verifier checks the entire quadratic-form matrix of (6), not merely random vectors.

## 4. Distance and within-class penalties

For each difference d let E_d be its n-d pair positions. The elementary exact
identity

    (n-d) sum_(e in E_d) f_e^2 - D_d^2
      = sum_(e<e' in E_d) (f_e-f_e')^2

and half of (5) give

    n||f||^2 - ||Bf||^2
      = (n/8)(||R_plus||^2+||R_minus||^2)
        + (1/2) sum_(a<b) (b-a) f_ab^2
        + (1/2) sum_d sum_(e<e' in E_d) (f_e-f_e')^2.   (7)

Equation (2) follows by dropping the two remaining square sums. This also
quantifies the near-equality case: a vector with arithmetic incidence energy
close to n||f||^2 must concentrate on short differences and be nearly constant
along each occupied difference class in the weighted norm appearing in (7).

For the full unweighted forbidden-four-set operator, the previously reviewed
operator identity gives a perturbation of norm at most40 on the zero-vertex-degree
space. Hence, on H_color,

    <f,A_forbid f> <= sum_(a<b) (n + 40 - (b-a)/2) f_ab^2.

The actual quartic problem has nonuniform genuine fourth moments. Replacing
those weights by a constant without an error estimate is not justified by this
result. The required weighted comparison remains open.

## 5. Exact validation and scope

`verify_cyclic_anticyclic_bound.py` checks the line-family Gram identities,
the cyclic and anticyclic projection formulas, and the complete integer matrix
identity (6) for every even n from2 through16. It also checks the within-difference
variance identity as an equality of quadratic forms. No floating-point value is
used in these checks. Earlier floating spectral experiments motivated the
argument but are not part of its proof.
