# Independent review of the all-degree branch-orbit rank bound

Reviewed source: `w14_cubic_trace/after10/branch_orbit_rank.md`; the
quartic specialization is also proved separately in
`quartic_branch_fields.md`. These concern a geometrically connected cubic
cover of the rational parameter line and rational equivariant maps. They
do not restrict an isolated numerical cube grid.

Let B be the geometric branch set, e its nonzero exponent vector modulo3,
and K=Q(omega). The norm relation to the genus-zero quotient gives an
Eisenstein action on the Jacobian J. With pi=1-sigma, pi^2 is3 times a
unit. Riemann--Hurwitz gives genus |B|-2 and hence |J[pi]|=3^(|B|-2).
Degree-zero divisors on the ramification points define a Galois-equivariant
map from M0, the sum-zero subspace of F3^B, to J[pi]. Changes by three
times a degree-zero branch divisor are principal by pullback from P1.
If such a divisor is principal, the defining function has invariant
divisor and therefore is a sigma-eigenfunction w^k R(t). Its branch
orders modulo3 are k*e. Thus the kernel lies in the line of e. Cardinality
forces that whole line as kernel and gives

    J[pi] = M0 / <e>.

No rational base point on C is needed. A rational section gives a map to
the constant E_delta. Zero induced map on Jacobians means a constant
map; an equivariant rational constant is the origin. Thus independent
sections induce independent homomorphisms. Since End_Q(E_delta)=Z,
the resulting quotient is E_delta^m. An invariant polarization supplies
a sigma-stable complementary subvariety up to isogeny.

The delicate integral step is valid. In the rational 3-adic Tate module,
intersect the E_delta^m subspace with the actual integral module. This
intersection is a saturated module over the DVR Z3[omega], so reduction
modulo pi injects into the full module's reduction. Every element of G_K
acts on this subspace by one common scalar, repeated m times, because
the two groups are identified equivariantly up to isogeny. That scalar
is1 modulo pi: all three fixed flexes of E_delta are K-rational.
Therefore this reduction contributes m fixed dimensions to J[pi]. This
proves the bound on rank using the actual lattice, even when the isogeny
has degree divisible by3. The assertion is deliberately over K; a
similar argument across complex conjugation would not preserve a
chosen pi-lattice and is not used.

For the finite branch permutation group G, let s be its number of orbits.
A fixed class in M0/<e> has a lift x with gx-x=k(g)e. The function k is
an additive F3-character and vanishes on each branch stabilizer, by
examining that fixed coordinate. For k=0 the lifts are orbit-constant,
with one independent degree condition precisely when at least one orbit
length is nonzero modulo3. Quotienting by <e> leaves dimension
s-epsilon-1. Conversely, for a character vanishing on all stabilizers,
assign -k(g)e_b to the coordinate g*b in each orbit. This is well-defined.
If k is nonzero, its values occur equally often on each orbit, so the
assigned vector has degree zero. It supplies every such character.
Consequently

    dim J[pi]^G = s - 1 - epsilon + dim T.

If one orbit length is prime to3, a nonzero character is impossible:
each stabilizer would lie in its index-three kernel. Then T=0 and the
section rank is at most s-2. This checks the stated modular invariant
lifting term, including the exceptional case where all orbit sizes are
divisible by3.

For a separable quartic, infinity is the sole exponent-two branch and
is rational; the four finite branches have exponent one. Rank at least
two therefore forces at least four K-orbits including infinity. The
finite roots over K are either all split or have one quadratic orbit
and two fixed roots. In the second case normality over Q preserves the
fixed pair and the nonsplit pair, so each gives a rational quadratic
factor and the first splits in K. The all-split case also partitions
into two rational quadratics by its orbits under Gal(K/Q). A rational
affine change sends the K-split pair to either +/-1 or +/-sqrt(-3).
Thus the two stated normal forms follow.

The independent 3-adic quadratic-annihilator proof in
`quartic_branch_fields.md` gives the same result: the quotient branch
module of a 3-cycle has a size-three Jordan block, while every G_K
operator on the two repeated elliptic directions and the remaining
elliptic factor satisfies an integral monic quadratic. The argument
uses the integral annihilator before reduction, avoiding a false
semisimplicity inference in characteristic3.

The all-degree theorem and its quartic consequence are accepted within
these hypotheses. No completeness of the remaining two-parameter
quartic forms, no full-grid witness and no root Lean result follows.
