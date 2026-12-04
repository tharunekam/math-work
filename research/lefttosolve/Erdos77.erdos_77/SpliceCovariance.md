# Cross-interface covariance and a mixed-incidence splice certificate

2026-12-04. Mathematical development, not a Lean-verified theorem. Parent
Erdos77.erdos_77 remains open, with both Target.lean obligations unchanged.
The route below is a strict strengthening of the previous first-moment
splice test in some finite examples; it does not determine the Ramsey root.

## 1. Setup and the exact conflict mass

Take two disjoint (k,k)-avoiders G,H, with orders g,h, k>=2. Independently
color all interface edges red with probability 0<p<1. A red crossing
witness E consists of a red i-clique of G and a red (k-i)-clique of H,
requiring every cross edge between these cliques to be red. Use the
analogous definition for a blue witness F. A witness's probability w(E)
is p^(i(k-i)) in red, or (1-p)^(i(k-i)) in blue. Color labels are retained
even at k=2. Let Z_R and Z_B be the two sums of witness probabilities.

For each cross edge e=(u,v), define L_R(e) (respectively L_B(e)) as the
sum of w(E) over red (respectively blue) witnesses containing e in their
cross-edge support. Define

    W = sum_e L_R(e) L_B(e).

A red clique and a blue clique in either block meet in at most one vertex,
including singleton cases. Therefore opposite-color crossing witnesses
share at most one interface edge. Consequently W is EXACTLY the sum of
w(E)w(F) over opposite-color pairs with intersecting cross-edge supports,
each conflicting pair counted once. It is not the expected number of
simultaneously occurring opposite witnesses (that number is zero for
conflicting pairs).

## 2. Global covariance certificate (new route)

**Theorem.** If g+h >= R(k), then

    W >= Pr(no red crossing witness) Pr(no blue crossing witness)
      >= product_E (1-w(E)),                              (1)

where the product ranges over both color families. In particular, if
Z_R,Z_B<1,

    W >= (1-Z_R)(1-Z_B).                                  (2)

Equivalently, either strict reverse inequality, with its indicated
hypotheses, certifies that SOME interface avoids all monochromatic
k-cliques and hence R(k)>g+h. This is valid even if Z_R+Z_B>=1.

**Proof.** Write f(X) for the indicator that at least one red crossing
witness occurs, and t(X) for the indicator that at least one blue
crossing witness occurs. Here X is the vector of independent Bernoulli(p)
red bits. Thus f is increasing and t decreasing in every coordinate.
Let Y be an independent copy of X. Order the m=gh cross edges, and
write T_j=(X_1,...,X_j,Y_(j+1),...,Y_m), j=0,...,m. Telescoping gives

    Cov(f(X),t(X)) = sum_(j=1)^m E[f(X)(t(T_j)-t(T_(j-1)))].

For each term condition on all coordinates other than X_j,Y_j. If
f_b denotes f evaluated at X_j=b, and t_b denotes t evaluated at the
hybrid vector with coordinate j=b, the conditional expectation is

    p(1-p)(f_1-f_0)(t_1-t_0).

This follows by multiplying the two Bernoulli expectations and
subtracting. Since f is increasing and t decreasing, its negative equals
p(1-p) times the indicator that j is pivotal for both functions in the
respective vectors.

If j is pivotal for f, at least one red witness E containing j has all
of its other required bits red in X. If j is pivotal for t, at least
one blue witness F containing j has all of its other required bits blue
in the hybrid vector. For any such fixed pair E,F, their other support
indices are disjoint by the opposite-clique intersection fact above.
Hence those two requirements use mutually independent underlying
Bernoulli variables, even though the hybrid vector uses some of X.
Their joint probability is w(E)/p * w(F)/(1-p).
A union bound over the pairs at j gives

    -Cov(f,t) <= sum_j sum_(E,F both containing j) w(E)w(F) = W.

At or above the exact Ramsey threshold, every coloring of the interface
has a crossing witness, since both internal blocks are avoiders.
Accordingly (1-f)(1-t)=0 for every outcome, so

    -Cov(f,t) = Pr(f=0) Pr(t=0).

For completeness, Harris positive association for monotone functions
of independent bits follows by induction on their number: decompose
covariance as the mean conditional covariance plus the covariance of
the two conditional means given the last bit. The first term is
nonnegative by induction; the second is nonnegative since both means
have the same monotonicity in that bit. For red witness complements,
all indicators are decreasing; for blue witness complements, all are
increasing. Apply this association repeatedly to the intersection of
the previous complements and the next complement. This gives
Pr(f=0)>=product_red(1-w(E)) and Pr(t=0)>=product_blue(1-w(F)).
Alternatively, separate union bounds give Pr(f=0)>=1-Z_R and
Pr(t=0)>=1-Z_B when both bounds are positive. This proves (1),(2).
No local lemma or asymptotic assumption is needed for (1),(2).

At k=2 with two singleton blocks, W=p(1-p) and (1) is equality.
Empty witness families are permitted (empty product one). If a color
family is empty but g+h>=R(k), its opposite family must cover all
assignments; this is impossible for nonempty cross-edge supports and
0<p<1. The theorem does not assert that a failed sufficient test
implies an unavoidable interface.

## 3. Exact mixed-incidence factorization and fixed-order thinning

Write r_i^G(u), b_a^G(u) for numbers of i-red-cliques, a-blue-cliques
containing u. Define the two-color, two-size vertex incidence

    I_G(i,a) = sum_(u in G) r_i^G(u) b_a^G(u).

Every opposite-color pair counted here meets exactly at u, so this
counts pairs meeting in exactly one vertex, not pairs counted with
a multiplicity greater than one. With j=k-i and b=k-a, expansion gives

    W = sum_(i,a=1,...,k-1) p^(ij) (1-p)^(ab)
          I_G(i,a) I_H(j,b).                              (3)

In particular the previous mixed pin identities concern a diagonal
slice of this full two-size mixed-incidence array. A red i-clique and
blue a-clique through u correspond to disjoint pins of sizes i-1,a-1
inside the opposite neighborhoods of u. Thus the previously checked
common-neighborhood and mixed-incidence theory is directly relevant;
there is no assumption that unequal-size counts equal the diagonal ones.

For a critical avoider C of order n=R(k)-1, take independent fixed-order
samples G=C[U], H=C[V] of sizes g,h<=n with g+h>=n+1, on disjoint
copies. As in SpliceCriterion.md, write tau_d(n,g)=choose(g,d)/choose(n,d)
for d<=n (zero when d>g or d>n). Since an opposite pair meeting once
has union size i+a-1,

    E I_G(i,a) = tau_(i+a-1)(n,g) I_C(i,a).

Independence of the two subset draws therefore gives the exact expectation

    E W = sum_(i,a) p^(ij)(1-p)^(ab)
          tau_(i+a-1)(n,g) tau_(j+b-1)(n,h)
          I_C(i,a) I_C(j,b).                              (4)

This is valid even when U,V overlap as original subsets. In the
complemented orientation of H, exchange red/blue counts before taking
the corresponding expectation, as in the first-moment argument.

For fair bits p=1/2, every witness has probability <= q=2^(-(k-1)).
For 0<=x<=q<1, log(1-x)>=-x/(1-q) by integrating 1/(1-x).
Equation (1) hence gives W>=exp(-(Z_R+Z_B)/(1-q)).
Jensen's inequality for exp yields the unconditional averaged constraint

    E W >= exp(-E(Z_R+Z_B)/(1-q)).                       (5)

Here E(Z_R+Z_B) is the explicitly thinned clique-spectra convolution
in SpliceCriterion.md. The right side uses the mean before the
exponential, not a false factorization of random products. Equations
(4),(5) are a joint constraint on critical-graph spectra AND mixed
incidences at all complementary sizes. They use maximum order via
unavoidability of every spliced graph, not just saturation of C by a
single vertex.

## 4. Exact instance strictly beyond the first-moment certificate

Take k=10, G the red complete 5-partite graph with 8 vertices per part
(blue inside parts), H the complement of a disjoint copy of G. Both
are (10,10)-avoiders of order 40; the largest red and blue cliques of
G have sizes 5 and 8. The color-resolved clique spectra are

    r_i = choose(5,i) 8^i, b_i = 5 choose(8,i), i>=1.

At p=1/2, the four nonzero terms of Z_R (i=2,3,4,5) are
25/512, 25/256, 175/1024, 35/128. The blue terms are in reverse order.
Consequently Z_R=Z_B=605/1024, and Z_R+Z_B=605/512>1.
The raw union-bound test at p=1/2 is inconclusive. In fact this
orientation has the same red and blue coefficient for each exponent
after reversing i, so the sum Z_R(p)+Z_B(p) is convex and symmetric
in p, minimized at 1/2. Thus *no constant bias* makes that first
moment less than one.

Automorphisms of the two blocks act transitively on interface edges;
each L_R and L_B is constant. Double count witness-edge incidence
to get L_R=L_B=(sum_i i(10-i)r_i b_(10-i)2^(-i(10-i)))/1600
=141/16384. Therefore

    W = 497025/4194304,
    (1-Z_R)(1-Z_B) = 175561/1048576,
    difference = 205219/4194304 > 0.

The covariance criterion certifies an avoiding interface for these
fixed internal graphs, even though the entire constant-bias
first-moment test fails. This is a finite illustration of strict
improvement, not a new record lower bound for R(10). Exact arithmetic
was reproduced with Python Fraction and integer binomial coefficients.

## 5. Complementary local-lemma certificate and remaining scale gap

For red event E, set M_B=max_E sum_(blue F conflicting with E) w(F);
define M_R with colors swapped. The conflict graph is lopsided:
forcing the bits of an event to its required value can only create
or preserve same-color events and leaves disjoint opposite events
unchanged. The same forcing proof as SaturationCensus.review.md
applies to arbitrary cross supports. The asymmetric lopsided local
lemma then shows that sqrt(M_R)+sqrt(M_B)<=1 suffices for avoidance:
for positive M_R,M_B put t=sqrt(M_R)/(sqrt(M_R)+sqrt(M_B)), u=1-t.
For nonisolated red events use x_E=(t/M_R)w(E), for nonisolated blue
events x_F=(u/M_B)w(F). Every such red w(E)<=M_R, hence x_E<=t<1;
similarly blue. The product over neighbors is at least one minus
their x-sum; for a red event this is >=1-u=t. Since t^2>=M_R,
the local-lemma inequality follows, and similarly for blue.
Isolated events use x=w; if either M is zero there are no conflict
edges, since probabilities are positive. The exact per-event
neighbor weight is the sum of opposite L over that event's interface
edges, without overcounting. In particular with D=floor(k^2/4),
D max L_R<=1/4 and D max L_B<=1/4 suffice.

This is not equivalent to (1). Local maxima can be useful even when
Z_R+Z_B is very large, while (1) supplies an averaged mixed-incidence
test without an LLL theorem. Both now provide concrete tests beyond
the old total-count upper envelope.

The missing distant-scale estimate remains: (5) is a LOWER constraint
on W, and (3) shows exactly which mixed incidences would need an UPPER
estimate on actual maximum-order critical graphs. If the expected
first moment is exponentially large, the right side of (5) is tiny;
there is no uniform estimate here forcing cluster-point uniqueness.
The verified common-neighborhood bounds only cap each pin extension,
not the number of compatible opposite pin pairs. Neither the finite
example nor (1)-(5) asserts any convergence or explicit value.
Next test: use the full two-size array I_C(i,a) in (4), rather than
repeating the binomial-envelope calculation. A useful comparison
requires a bound on W or on opposite edge loads at reduced block
orders that is strong at a separated diagonal scale. Check endpoint
terms before any asymptotic inference.

## Verification and provenance

Prior immutable helper inventory: commit 42953bd31a6594aa198a65f5035f7feef97fd6f1.
The current input commit 48ef7814b07029ebe014b7e5fdfe1f41091eefeb
has identical Git object IDs for all 50 existing Lean and receipt/command
files in the target directory; both recursive tree reads were untruncated.
Reviewed exact RamseyBounds.Checkpoint3, Support, MixedPins.Checkpoint3,
MixedMoments.Checkpoint1, SaturationCensus and other finite receipts and
their recorded source hashes against STATE and CHECKPOINT_INVENTORY.
No new Lean kernel or independent subagent receipt is claimed.
The current execution environment has no Lean/lake/elan or previous
/workspace toolchain, and direct GitHub access failed DNS resolution.
The new algebraic Lean component is deliberately saved as an uncompiled
draft, not added to verified_helpers. The next pinned compiler run must
check it and audit its axioms before any verified designation.
