# Exact local classification for the aligned semiprime branch

This is a root-authored ordinary mathematical addendum to the separately
reviewed alignment obstruction and the coefficient-c semiprime criteria.
It identifies when the size hypothesis in the local classification follows
automatically from the actual alignment. It is not a simultaneous existence
proof or a Lean verification result.

Write C(N)=binomial(2N,N), V_p(N)=v_p(C(N)), and
W_L(N)=the product of N-j for 0<=j<L. Assume L>=19 and the prime-power depth
condition: for every prime p<=L there exists an exponent a_p with
p^a_p dividing N+1 and p^a_p>L. The exact deep R4 modulus supplies this
condition; the separately reviewed composed formal candidate has that precise
interface. Full small-prime payment, when used below, is a separate premise
supplied by all of the R4 admissibility conditions.

## 1. A stronger uniform height consequence

Use the eight distinct primes 2,3,5,7,11,13,17,19. Each is at most L, so the
depth hypothesis supplies eight pairwise coprime prime powers, each greater
than L, all dividing N+1. Their product divides N+1 and exceeds L^8. Thus

\[
N+1>L^8.
\]

Suppose c<=L, c>=1, and N+1=c(r_c+1), as supplied by normalized alignment.
Then r_c+1=(N+1)/c>L^8/c>=L^7. Since r_c is integral,

\[
r_c\ge L^7.
\tag{1}
\]

This elementary height bound uses only eight fixed primes. It does not need
an asymptotic estimate for the primorial or the number of primes up to L.

## 2. A paid semiprime factor automatically has large component primes

Suppose r_c=pq with distinct primes L<p<q. Then

\[
N=cpq+(c-1).
\]

If q>=2cp, primality makes equality impossible, so 2cp<q. Also 2(c-1)<q.
The base-q expansion of N therefore has exactly the two possibly nonzero
digits cp and c-1, both below q/2. Doubling produces no carries and V_q(N)=0.
Consequently q-payment requires

\[
q<2cp.
\tag{2}
\]

Conversely, whenever (2) holds, it and (1) give

\[
2cp^2>pq=r_c\ge L^7.
\]

If p<=4c^2, the left side is at most 32c^5<=32L^5<L^7 because L>=19.
This is a contradiction. Thus

\[
p>4c^2.
\tag{3}
\]

The implication (2)=>(3) requires the alignment height. It is not valid for
arbitrary small endpoints, and it does not assert that every normalized
factor in a successful aligned window is semiprime.

## 3. Exact carry classification

Under (2), let

\[
a=\left\lfloor\frac{cq}{p}\right\rfloor,\quad b=cq\bmod p,
\qquad
d=\left\lfloor\frac{cp}{q}\right\rfloor,\quad f=cp\bmod q.
\]

The base-p expression is N=ap^2+bp+(c-1). By (3), its units digit produces
no carry. Moreover a<2c^2, so even after a carry from b the next sum is at
most 2(2c^2-1)+1=4c^2-1<p. There are no higher carries. Since p is odd,

\[
V_p(N)=\mathbf 1_{\,2(cq\bmod p)>p}.
\tag{4}
\]

Similarly N=dq^2+fq+(c-1), with d<c and 2d+1<=2c-1<q. Therefore

\[
V_q(N)=\mathbf 1_{\,2(cp\bmod q)>q}.
\tag{5}
\]

The strict inequalities are unambiguous because p and q are odd. Combining
the zero-payment argument outside (2) with (4)-(5), both primes are paid
exactly when

\[
q<2cp,\qquad 2(cq\bmod p)>p,\qquad 2(cp\bmod q)>q.
\tag{6}
\]

When (6) holds, both valuations equal one. No inspection of the enormous
central binomial coefficient is needed to apply this criterion.

## 4. The whole-window equivalence, with the unresolved premise explicit

Suppose every normalized factor r_c, 1<=c<=L, is a product p_c q_c of two
distinct primes larger than L. No such prime can occur in two different
window terms: it would divide their nonzero difference, whose absolute value
is smaller than L. Thus each of these 2L primes has full window cost one,
and the other window primes come from L!.

If every prime at most L is already paid, then

\[
W_L(N)\mid C(N)
\quad\Longleftrightarrow\quad
\text{condition (6) holds for every }c=1,\ldots,L.
\tag{7}
\]

In the actual deep R4 route, use all admissibility conditions to supply the
small-prime premise, and the exact modulus to supply depth. Equation (7)
is an exact characterization of the semiprime branch of that route. It is
not a characterization of every possible successful window, and it proves
neither existence nor positive density of simultaneous semiprime factors.

With N+1=M u, the outstanding requirement remains one common integer u
for which all linear values (M/c)u-1 have the required two-prime
factorizations and residue inequalities. Solving individual c conditions,
choosing finitely many congruences, or counting isolated governor values
does not discharge that common-u requirement.

## Sources and checks

The exact selected-repository alignment source is
`reductions/Erdos396.erdos_396.R1.H2.R1.H3.R4.lean`, at commit
`3b6b263ff8e2e361638a5e5ba920cb7989d174dc`, blob
`dc5d6dd8b3463f8d5600dea352d6ee35bd440c63`.

The generic large-p classification and its interval formulation are in
`SEMIPRIME_PAYMENT_CLASSIFICATION.md`. Root independently checked its
integer criterion on 248,948 prime pairs using factorial-floor valuation
sums; the reproducible audit is `semiprime_corridor_root_audit.py` and
`SEMIPRIME_CORRIDOR_ROOT_AUDIT.json`. Those finite checks support arithmetic
sanity only. The arguments above supply the ordinary universal deductions;
they require independent review and do not inherit a Lean verdict.
