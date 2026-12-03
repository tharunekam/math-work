# Finite congruence and corridor feasibility

This ordinary addendum concerns only the congruence, unit, and local-corridor
projection of the simultaneous semiprime equations. It does not match common
endpoint sizes, prove the factor equations exactly, or establish primality.
It is not a Lean helper and is not an endpoint construction.

Fix integers \(L\ge1\), \(Q\ge1\), and \(M\ge1\), with \(c\mid M\) for
every \(1\le c\le L\). Write \(A_c=M/c\). Choose an integer
\(D>4L^2+2\), put \(K=QD\), and define

\[
p_c=(2c-1)K+1,\qquad q_c=2cK-1.
\tag{1}
\]

For any positive integer \(T\), take \(u=QT\). These representatives satisfy,
simultaneously for all \(1\le c\le L\),

\[
p_c\equiv1\pmod Q,\qquad q_c\equiv-1\pmod Q,
\qquad p_cq_c\equiv A_cu-1\pmod Q.
\tag{2}
\]

Both representatives are coprime to \(Q\). This holds even if \(Q\) is chosen
to include any prescribed finite set of primes or prime powers. Because
\(A_cu\ge1\), the displayed normalized value is also an ordinary nonnegative
integer.

The representatives are all distinct: \(q_c-p_c=K-2>0\), and
\(p_{c+1}-q_c=K+2>0\). Moreover \(p_c\ge K+1>4L^2\). They lie in the strict
paid corridor used by the sufficient local criterion. Indeed, writing
\(\delta=K-2=q_c-p_c\), exact subtraction gives

\[
p_c-(2c-1)\delta=4c-1>0,
\]

and

\[
2c\delta-p_c=K-4c-1>0.
\]

Thus

\[
(2c-1)(q_c-p_c)<p_c<2c(q_c-p_c).
\tag{3}
\]

The same elementary inequalities also give the two exact cofactor-remainder
tests, without requiring primality. Since \(c\le2c-1\),
\(0<c\delta<p_c<q_c\), and therefore

\[
cq_c\bmod p_c=c\delta,\qquad
cp_c\bmod q_c=q_c-c\delta.
\]

The right inequality in (3) gives \(p_c<2(cq_c\bmod p_c)\), and the left gives
\(2c\delta<q_c\), hence \(q_c<2(cp_c\bmod q_c)\). Also

\[
2cp_c-q_c=4c(c-1)K+2c+1>0,
\]

so the necessary ratio condition \(q_c<2cp_c\) holds as well.

## The exact limitation

This construction shows that no inconsistency follows from this particular
finite modular projection together with its unit and corridor conditions:
there is an explicit assignment satisfying all of them. It does not show that
the assigned factors are primes, that every conceivable extra arithmetic
constraint is compatible, or that the normalized equations hold as integer
equalities.

In fact, the representatives in (1) deliberately make the missing common-size
condition visible. If both the \(c=1\) and \(c=2\) equations held exactly, they
would require respectively

\[
N+1=p_1q_1+1=2K^2+K
\]

and

\[
N+1=2(p_2q_2+1)=24K^2+2K.
\]

These numbers differ by \(22K^2+K>0\). Thus, for \(L\ge2\), this certificate
is explicitly not an exact simultaneous factorization. Its purpose is to
separate a feasible finite congruence calculation from the unresolved common
integer endpoint requirement. It proves neither existence nor positive density
of the actual simultaneous semiprime branch.

The equations and corridor are those used in
`crt-analysis/continuation-0407/BALANCED_SEMIPRIME_CRITERION.md` and
`ALIGNED_SEMIPRIME_EXACT_CRITERION.md` for the selected
`tharunekam/open-math-agents` repository.
