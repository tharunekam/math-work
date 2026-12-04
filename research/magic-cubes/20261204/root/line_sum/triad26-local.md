# The prospective rank-26 original-row surface has points at every place

Set d₁=1144421889, d₂=349043376293530, d₃=137006962414679910. Seek
a,b,c,u,v,w over Q with a³+b³=d₁u³, b³+c³=d₂v³, c³+a³=d₃w³.
Such a positive distinct triple (a,b,c) is a candidate original row,
not a full semi-magic square. We prove the locus with nonzero variables
and pairwise distinct a,b,c has real points and points over every Q_p.
This is a local theorem; it does not imply a single rational row.

At the real place take any different positive a,b,c. For every prime
p≤500 and every prime dividing 3d₁d₂d₃, triad26_local.json provides
three different positive integers a,b,c. The three ratios of pair sums
to the d_i are all nonzero cubes in Q_p. There are 97 finite certificates
(95 primes through 500 plus 1231 and 4831). The producer and distinct
verifier in triad26_local.py check that each valuation is divisible by
3 and the residual unit is a cube mod p (mod 9 at 3). At p≠3 simple-root
Hensel lifting suffices, including at 2. At 3 use the explicit unit
criterion in pair-content.md. These local triples may differ by prime.

For the remaining primes p≥503, all three classes are units. Work first
over F_p. Put a=1. The smooth geometrically integral genus-one plane
cubic 1+b³=d₁u³ has at least p+1−2√p projective points. Exclude the
points at infinity, u=0, b=0, and b³=1, at most 18 points by the
degree-three plane model. Choose an affine b with b³ neither 0 nor 1
and u nonzero.

With this b fixed, consider the complete intersection in P³ with
coordinates [c:v:w:t] given by d₂v³=c³+b³t³, d₃w³=c³+t³. Any two of
the four columns of its 2-by-4 coefficient matrix are independent,
so the Jacobian criterion gives smoothness in characteristic p.
Over the algebraic closure the two Kummer radicands c³+b³ and c³+1
have simple disjoint zero sets; they are independent modulo cubes.
This gives a geometrically connected degree-nine cover of the c-line.
Its six finite branch values each have three points of index three;
infinity is unramified. Riemann–Hurwitz gives 2g−2=−18+36=18, so g=10.

Hasse–Weil gives at least p+1−20√p rational points. Remove the six
hyperplanes t=0, c=0, v=0, w=0, c=t, c=bt. Each cuts at most nine
points on the geometrically integral degree-nine curve, so at most
54 are discarded. For p≥503 the lower bound exceeds 54: at 503 use
450²>400·503, and x+1−20√x increases for x>100. An affine point
remains, with a,b,c all nonzero and different and u,v,w all units.
Choose integer representatives for a,b,c and lift the three separate
nonzero cube roots by Hensel. This proves the all-primes claim.

The standard point bound used here: F. Oort, The Weil Conjectures,
section on Hasse–Weil, https://people.stat.ucla.edu/ywu/Weil.pdf .
The finite enumeration, curve argument and boundary count above are
for these row equations and do not invoke a global local-to-global
principle. The rank claims use the tables cited in pair-content.md.
