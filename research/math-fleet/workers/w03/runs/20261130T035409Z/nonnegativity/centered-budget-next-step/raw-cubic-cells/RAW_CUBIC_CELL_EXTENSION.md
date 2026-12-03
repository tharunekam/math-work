# Positive Laplace cells and the actual-cutoff boundary obstruction

## Result

The proposed one-prime cell argument is valid for positive Laplace-mixture
kernels, including 1/(ijk), products of inverse powers, and their
sign-adjusted derivatives. It extends to complete simultaneous CRT cells
with every prime factor retained.

Two precise limits prevent that extension from proving the actual weighted
composition sign:

1. Entrywise multiplication by another prime's positive, reflection-symmetric
   weight need not preserve a one-prime cell's positivity. An explicit
   two-prime family is negative for the literal reciprocal kernel.
2. At the full degree-complete modulus, no complete CRT cell fits inside the
   positive compositions of degree n>=5. Positivity of complete cells does
   not control the pieces cut off by that boundary.

The first limitation is also witnessed by one complete-cutoff cell at
degree 66. Its exact sum is
\[
\boxed{-\frac{93557683543}{11232277056000}<0.}
\tag{1}
\]
This is a negative cell, not a negative complete raw cubic moment, first-row
coefficient, or catalogue coefficient. No such complete coefficient is
computed here. Earlier frozen packets are unchanged.

## 1. Literal raw-cubic normalization

Use the reviewed first-row finite-cutoff law: independently include each odd
prime p<=n in D with probability 1/(p+1), and set
\[
L_D(x)=\sum_{k\ge1}Y_k(D)x^k/k,
\qquad
Y_k(D)=\prod_{\substack{p\mid k\\p\ {\rm odd}}}(1-pI_p).
\]
Thus the ordered composition (i,j,k), with i+j+k=n, contributes
\[
\frac{\mathbb E(Y_iY_jY_k)}{ijk}
=\frac1{ijk}\prod_{p\ {\rm odd}}J_p(t_p),
\qquad
J_p(t)=\frac{p+(1-p)^t}{p+1},
\tag{2}
\]
where t_p is the number of parts divisible by p. Primes absent from all
three parts have t_p=0 and factor one, so (2) includes the actual cutoff.
All prime powers in the parts remain present; no squarefree restriction on
i,j,k is made.

For an odd p, J_p(0), J_p(1), J_p(2) are positive and J_p(3)<0. A negative
p-local weight is therefore possible only when p divides all three parts,
and hence only when p divides n.

## 2. The one-prime theorem really preserves Laplace kernels

Suppose p divides n. Put h=(p-1)/2. A cell centered at (pA,pB,pC), where
A,B,C>=1 and p(A+B+C)=n, consists of
\[
(i,j,k)=(pA+u,\ pB+v,\ pC-u-v),\qquad -h\le u,v\le h.
\tag{3}
\]
Every point is a positive composition. The only negative local weight is
at u=v=0. Every other weight is positive and is unchanged by
(u,v) being replaced by (-u,-v).

There are (p-1)(p-2) points of incidence zero and 3(p-1) noncentral points
of incidence one. Thus the uniform cell sum is
\[
(p-1)(p-2)+\frac{3(p-1)}{p+1}+J_p(3)
=\frac{p^2}{p+1}>0.
\tag{4}
\]

For a kernel represented by a positive measure as
\[
f(x_1,x_2,x_3)=\int_{[0,\infty)^3}
 e^{-x_1t_1-x_2t_2-x_3t_3}\,d\nu(t),
\tag{5}
\]
assume its values at the finitely many cell points are finite. Opposite
offsets contribute twice their common positive weight times a cosh.
Their local Laplace sum is consequently at least (4). Integration gives
\[
\boxed{\sum_{(i,j,k)\text{ in the cell}}J_p(t_p)f(i,j,k)
\ge\frac{p^2}{p+1}f(pA,pB,pC).}
\tag{6}
\]
The reciprocal kernel is included by integrating with respect to ordinary
Lebesgue measure in (5). Products of inverse powers follow from the
corresponding positive gamma densities. Multiplying that measure by
nonnegative monomials also covers sign-adjusted derivatives. No general
representation theorem for completely monotone functions is needed.

Choosing the nearest multiples of p for i and j partitions all positive
compositions into full cells and boundary pieces. A boundary piece has no
valid negative center: whenever all three parts are positive multiples
of p, A,B,C are positive and its whole cell (3) is present. Boundary
pieces therefore have only positive p-local weights. If p does not divide
n, every local weight is positive from the outset. This proves the
one-prime raw-cubic sum is positive wherever the positive composition set
is nonempty.

## 3. A positive added-prime factor can destroy that property

Take p=3 and q=7. For every integer t>=1 choose the complete p-cell
\[
(i,j,k)=(21t+u,\ 21t+v,\ 21t+3-u-v),\qquad u,v\in\{-1,0,1\}.
\tag{7}
\]
Its total is 63t+3, which is not divisible by seven. The q-local weight
is therefore positive everywhere. It is also reflection-symmetric:
seven divides the first part exactly when u=0, the second exactly when
v=0, and never the third within this cell.

The combined p,q weights have the following four classes:

| Offsets | Number | Combined weight per point |
|---|---:|---:|
| (0,0) | 1 | -215/32 |
| Exactly one of u,v is zero | 4 | 1/32 |
| (1,-1), (-1,1) | 2 | 1/4 |
| (1,1), (-1,-1) | 2 | 1 |

Their uniform sum is
\[
-\frac{215}{32}+\frac{21}{8}=-\frac{131}{32}<0.
\tag{8}
\]
The constant kernel itself is a positive Laplace mixture, so (8) already
refutes closure under this entrywise multiplication of prime weights.

The literal reciprocal kernel is negative as well, for every t>=1.
Writing a=21t and c=21t+3, at any positive-weight cell point its ratio
to the central reciprocal is at most
\[
\left(\frac a{a-1}\right)^2\frac c{c-2}
\le\left(\frac{21}{20}\right)^2\frac{24}{22}.
\]
The total positive weight is 21/8. Therefore the entire two-prime cell
sum is at most
\[
\boxed{
-\frac1{a^2c}
\left\{\frac{215}{32}
-\frac{21}{8}\left(\frac{21}{20}\right)^2\frac{24}{22}\right\}
=-\frac{15671}{4400a^2c}<0.}
\tag{9}
\]
This infinite statement concerns the specified two-prime weights. It does
not substitute them for the complete cutoff.

## 4. One actual-cutoff witness

At t=1 the cell has total 66. Its parts lie between 20 and 26. The only
active odd primes are 3,5,7,11,13,23; every other odd prime through 66
has incidence zero at every cell point. The full expectation (2) gives:

| (u,v) | (i,j,k) | Full contribution E(Y_i Y_j Y_k)/(ijk) |
|---|---|---:|
| (-1,-1) | (20,20,26) | 1/41600 |
| (-1,0) | (20,21,25) | 1/96000 |
| (-1,1) | (20,22,24) | 1/3041280 |
| (0,-1) | (21,20,25) | 1/96000 |
| (0,0) | (21,21,24) | -215/338688 |
| (0,1) | (21,22,23) | 1/97929216 |
| (1,-1) | (22,20,24) | 1/3041280 |
| (1,0) | (22,21,23) | 1/97929216 |
| (1,1) | (22,22,22) | -989/127776 |

Their sum is exactly (1). The two-prime-only reciprocal sum at the same
cell, kept distinct from this actual calculation, is
-6495934777/16848415584000.

Prime-two completion does not reverse this sign. For a triple of fixed
total n, the number of even parts has parity n+1. Its local prime-two
factor is therefore (2+(-1)^(n+1))/3, equal to 1/3 at n=66. This is also
the reviewed full first-row multiplier. The first index is one, so no
further common-divisor dilation is missing. The cubic term in the
half-power first row carries the additional positive factor 1/24.

Consequently the negative cell is present in the actual first-row cubic
expansion. Other cells and higher orders are not evaluated or assigned a
sign. This calculation is not a negative complete moment or mean.

## 5. A valid simultaneous-prime extension

Fix a positive integer n. Let P be any finite set of odd primes, M their product, and choose integer
CRT idempotents b_p with b_p=1 modulo p and b_p=0 modulo every other prime
in P. Take an integer center c=(c_1,c_2,c_3) of total n. For each p in P dividing n,
require all three c_i to be divisible by p. No such requirement is
needed for p not dividing n.

Independently choose integer u_p,v_p in the centered complete residue intervals
[-(p-1)/2,(p-1)/2], and form offsets
\[
\Delta_1=\sum_p b_pu_p,\qquad
\Delta_2=\sum_p b_pv_p,\qquad
\Delta_3=-\Delta_1-\Delta_2.
\tag{10}
\]
Suppose every resulting c+Delta is a positive composition. This is a
complete simultaneous CRT cell, with all its prime factors retained.
There are exactly M^2 distinct points: modulo each p the first two
coordinates recover u_p,v_p, whose chosen integer intervals contain
one representative of every residue. The p-local incidence is exactly
that of (c_1+u_p,c_2+v_p,c_3-u_p-v_p) modulo p.

The weights in this theorem are the product over P. To apply it to a
complete-cutoff expectation, P must contain every prime having nonzero
incidence anywhere in the cell; omitted primes must act identically
as one. Other periodic prime weights cannot silently be absorbed into
the Laplace kernel.

For a Laplace kernel (5), its weighted sum factors inside the integral:
\[
\int e^{-c\cdot t}\prod_{p\in P}\Lambda_p(t)\,d\nu(t),
\tag{11}
\]
where Lambda_p is the sum over that prime's u_p,v_p of its local
moment weight times
exp(-b_p u_p(t_1-t_3)-b_p v_p(t_2-t_3)).

If p divides n, the centered one-prime argument gives
Lambda_p(t)>=p^2/(p+1)>0. If p does not divide n, no triple can have
incidence three, so every summand of Lambda_p is positive. Thus (11)
is positive for every nonzero positive measure yielding finite kernel
values on the cell.

This is a genuine multi-prime extension, including all mixed terms.
The interchange is justified by a finite sum of integrable terms; all
cell points were assumed positive and their kernel values finite.
The crucial operation is a tensor product of complete residue measures,
followed by summing their offsets. It is not the entrywise multiplication
on a small p-cell refuted in Sections 3 and 4.

## 6. Why the literal full-cutoff cells do not cover the problem

For n>=5 take the actual odd-prime product M=product_(odd p<=n)p.
Then M>=15 and
\[
\boxed{M>n+2.}
\tag{12}
\]
Indeed, if M-2<=n, the odd integer M-2>1 has an odd prime divisor at
most n. That prime divides both M and M-2, a contradiction.

As the u_p vary, the first coordinate in (10) runs through M distinct
residue classes modulo M. Positive compositions of n permit only the
n-2 integers 1,...,n-2 in that coordinate. Since M>n-2, no such
complete CRT cell can lie inside the actual positive composition set.

Therefore the positive extension in Section 5 cannot by itself be
used as a full-cutoff cell decomposition. Its cells must be cut by the
positive-composition boundary, and deleting atoms need not preserve
the positive Laplace factors. The actual negative cell in Section 4
also rules out simply treating the other prime factors as harmless
positive multipliers while using smaller single-prime cells.

Primes acting trivially on a particular region can of course be
omitted there. Adaptive smaller-modulus groups, assignments across
boundary pieces, or a different weighted composition identity remain
possible. This note does not rule them out. The missing step is a
controlled boundary allocation retaining the nontrivial remaining
prime factors; complete monotonicity alone supplies no such bound.

## 7. Verification and contribution scope

The checker treats exactly the displayed nine compositions. It compares
the local moment product with a direct expectation over the 64 states
of their six active odd primes, and checks the two-prime class weights
and reciprocal bound. It computes no complete coefficient and performs
no range search or native check.

The reviewed centered-budget packet supplies the raw logarithm and
first-row normalization. The parent proposed the nearest-multiple
one-prime convexity argument; that contribution is disclosed. The
Laplace formulation, simultaneous-cell extension, explicit obstruction,
and actual-cutoff arithmetic are proved above. Parent discussion is
not independent review. No novelty or full-sign claim is made.
