# A nonlinear submask recurrence for genuine right diagonals

Tigran Nersissian gives this Newton-support calculus for the singleton
Rule 30 diagonals. In his notation A(j,n) is the indicator of membership
of n in S_(j+1). His Theorem 6 and Remark 10 specify this index shift.
Theorems 7 and 8 identify OR convolution and increment in Pascal
coordinates. Remark 14 gives the rotated Rule 30 recurrence. His
companion paper attributes the least Newton index to first contact.
The formulas below specialize this prior work to W09's dyadic comparison.

T. Nersissian, *Diagonal Bases and Diagonal Periods of Elementary Cellular
Automata*, arXiv:2609.25078v1, §§8, 10.1 and 10.2.
https://arxiv.org/html/2609.25078v1

T. Nersissian, *Diagonal Periods and Newton Supports of Rules 30, 86 and
135*, arXiv:2609.25077v1.
https://arxiv.org/abs/2609.25077

Let R_j(t)=x(t,t-j) for j>=0, and put R_j=0 for negative j. The Rule30
update itself gives R_0(t)=1 and, for j>0,

    R_j(t+1)+R_j(t) = R_(j-1)(t) OR R_(j-2)(t),   R_j(0)=0.

This is the standard moving-right-diagonal recurrence used in the
sponsor diagonal work and in W09's preserved dyadic source analysis.
The Boolean OR is essential; it is not an independent forcing field.

Let e_n(t)=binom(t,n) modulo2. Pascal's identity gives
e_(n+1)(t+1)+e_(n+1)(t)=e_n(t). Lucas' parity formula says e_n(t)=1
exactly when n is a binary submask of t. In particular
e_a(t)*e_b(t)=e_(a bitwise-OR b)(t). These identities also give a
direct construction and uniqueness of the Newton coefficients below:
the binomial values at t=0,1,... form a unit lower triangular matrix.

Expand R_j(t) as XOR_n A(j,n)e_n(t). For any fixed t only n<=t can
contribute. In fact the expansion for each fixed j is finite by
induction on j: finite supports stay finite under bitwise union and
the following increment. The base is A(0,0)=1 and zero for every other
entry of row0; negative-index rows are identically zero. For j>0
and n>=0,

    A(j,0) = 0,
    A(j,n+1) = A(j-1,n) + A(j-2,n)
             + SUM_{a bitwise-OR b=n} A(j-1,a)*A(j-2,b)  (mod 2).

Proof: expand u OR v=u+v+uv, use the product identity, then prefix-sum
in t. Prefix summing e_n produces e_(n+1) with zero constant term,
exactly the initial condition for row j. Nothing from an arbitrary
history or negative age enters. Every subindex a,b of n is <=n;
truncation at a finite coefficient column is therefore exact.

**Support and center readout.** R_j(t)=0 when 2t<j by singleton support.
The triangular binomial transform therefore gives A(j,n)=0 whenever
2n<j. The two boundary entries A(2n,n)=1 for n>=0 and
A(2n-1,n)=1 for n>=1 follow from the black left edge and its black
first subdiagonal, respectively. These boundary values alone do not
determine the center.

For every j the actual center is

    c(j) = XOR_{a binary submask of j} A(j,a).

For H=2^k and 0<=r<H, a submask of H+r either is a submask of r, or is
H+u with u a submask of r. In the former case a<=r and 2a<=2r<H+r,
so the coefficient vanishes. Hence

    c(H+r) = XOR_{u binary submask of r} A(H+r,H+u).

In particular c(H)=A(H,H). This eliminates many Newton coefficients
for sparse offsets, without determining the remaining coefficient.

For the older W09 comparison M=4^a, MH is again a power of2, so the
corresponding mismatch at offset r is exactly

    XOR_{u submask r} [A(H+r,H+u) + A(MH+r,MH+u)].

For a general multiplier M=m+1 and the same r, use all pairs
ell submask M, u submask r for which 2(ell*H+u)>=M*H+r in the
readout of c(MH+r). The terms A(MH+r,ell*H+u) have coefficient1.
This gives an alternative expression for the very same actual center
mismatch as W09's Duhamel residual.

**Sparse-column simplification.** If n=2^k and j>=3, the only
possible OR-product pairs are (0,n),(n,0),(n,n). The first two terms
vanish since A(j-1,0)=A(j-2,0)=0. Thus

    A(j,n+1) = A(j-1,n) OR A(j-2,n).

This is a genuine one-column simplification. It does not recurse from
n=2^k to the next power without intervening columns. The full union
convolution reappears when n has more binary digits. No closed
bounded-state scale-to-scale recurrence follows, and no odd residual
at arbitrarily large scales is established here.

The sparse-column OR formula follows by specializing Nersissian's
coefficient product to an index with one binary digit. The dyadic
readout follows by restricting his support expansion using first
contact. The argument here supplies no further cross-scale identity
which would decide those center comparisons.

The claims_audit agent independently checked the recurrence, both
support-frontier coefficients, the dyadic submask reduction, and the
power-column OR simplification. The separate finite sanity check
`check_actual_coefficients.py` reconstructs all 65 complete rows through
age64 from the coefficients and compares them with direct set-based
Rule30 evolution. It also checks 64 dyadic center readouts and six
power-column simplifications. All passed; `actual-coefficient-check.json`
is the receipt. This bounded computation does not prove the unresolved
cross-scale mismatch assertion.

