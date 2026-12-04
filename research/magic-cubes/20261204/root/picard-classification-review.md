# Independent review of the bielliptic Picard source

This reviews `w14_cubic_trace/after10/picard_classification.md` and its
explicit six-root construction. It does not prove the nine-cube target.
The symmetric generic strip and later numerical searches have separate
proof obligations and are not assumed here.

## Exact new source and its complete group

Put f=t^4+22t^2-135 and D=4f. The independent SymPy script
`picard_seed_audit.py` imports no discovery code. It checks the displayed
points A(t), A(-t), V and W on Y^2=X^3-432D^2, the identities
A(t)+A(-t)=V and A(t)-A(-t)=W, and both raw root coordinates. Dividing the
Weierstrass coordinates by w^2,w^3 on C:w^3=f gives maps to the constant
curve with coefficient -6912. Their invariant differentials, expressed as
multiples of dt/w^2, are respectively (t+5)/3, (t-5)/3, 2t/3 and 10/3.
The two maps are therefore independent over Q.

The degree of A is four: X(A)/w^2 has poles of order two at the two
branches t^2=5, and order four at infinity. At t^2=-27 its numerator
has order three, so those branches are not poles. The involution gives
the same degree for A(-t). V is the degree-two quotient followed by a
degree-three isogeny, hence has degree six. The odd map has a pole of
order ten at infinity, order two at the three points over t=0, and
order two at each branch t^2=5. Its degree is ten. The resulting degree
pairing on A,A(-t) is [[4,-1],[-1,4]], consistent with both group identities.

Every rational equivariant map sends the unique rational infinity branch
to the rational fixed flex, the origin. Constant equivariant maps are
therefore zero. Pullback of the invariant differential is injective on
this group. Its rational eigenspace has basis dt/w^2,t dt/w^2, so the
group has rank at most two. Its two parity subgroups under t -> -t each
have rank one. The maps V,W are primitive in those subgroups because
degrees six and ten have no nontrivial square divisors. If an integral
map has twice its parity components nV and mW, n,m must have the same
parity: otherwise subtracting integral V,W and, when necessary, A would
make half of a primitive parity generator integral. Conversely A and
A(-t) realize exactly that common-parity lattice. Thus they form a full
integral basis, without a numerical saturation assumption.

At t=15 the independently checked positive pairs are
(2648/43,3308/43), (6268/73,6928/73), and
(144286/10587,643246/10587). All six roots are distinct and every upper
cube minus the corresponding lower cube is exactly 221760. The separate
V,V+W,V-W strip also passes exact Fraction checks. These are six-root
strips, not complete grids.

## Classification inputs and rational twists

The primary source is Laga and Shnidman, *The geometry and arithmetic of
bielliptic Picard curves*, JLMS112 (2025), e70347,
https://londmathsoc.onlinelibrary.wiley.com/doi/full/10.1112/jlms.70347.
Root read Proposition6.18, Table1, Lemma6.2 and the preceding definition
of the CM order directly. They give the rational marked CM table and
identify the nonsimple Pryms with squares of CM elliptic curves up to
geometric isogeny. The entries with CM field Q(sqrt(-3)), excluding
degenerations, have marks 256/135,135/256,-48384/15625,-15625/48384.
The rational classification below is a deduction using those results,
not a theorem quoted from the paper.

For C:w^3=t^4+a t^2+b, rank two requires both parity lines to map to
the target Fermat elliptic curve. The even quotient is
Y^2=X^3+c with c=a^2/4-b. A target E_delta has coefficient -432delta^2.
If two j=0 curves are Q-isogenous, the ratio of their Weierstrass
coefficients is a sixth power in K=Q(sqrt(-3)). Indeed all geometric
endomorphisms are defined over K. Composing an isomorphism from a chosen
sixth root with a nonzero isogeny forces that sixth root to be fixed by
Gal(Qbar/K). Rational sixth powers of elements of K are either rational
sixth powers or -27 times such powers. In particular the coefficient
squareclass can only change by 1 or -3.

At the four surviving marks, the even coefficient squareclasses are
1,-15,21,1; these were recomputed exactly in `picard_exception_audit.py`.
The two middle marks cannot map to E_delta, for any rational twist.

For the last mark, root independently counted C and its even quotient
over F13 and F169, using a fresh polynomial-basis field z^2=2. The counts
are C:(18,170) and E:(21,147). Thus E has trace -7 and the Prym polynomial
is T^4-3T^3+16T^2-39T+169. A quadratic twist of E has unramified trace
7 or -7; the resulting hypothetical Prym middle coefficients would be
-2 or -44, neither 16. A ramified twist at13 cannot occur as a quotient
of this good-reduction Prym. This verifies the arithmetic exclusion.

The arbitrary-twist reduction is also needed. A model (a*nu,b*nu^2)
is obtained after gamma^6=nu by (t,w)->(gamma^3*t,gamma^4*w).
The common cubic character on the Prym and even quotient cancels in
an equivariant homomorphism; their difference is the quadratic character
of sqrt(nu), since the involution acts by -1 on the Prym. Composing with
the dual of the even isogeny therefore reduces every hypothetical rank-two
twist to exactly the good-reduction quadratic-twist test above. This
does not assume that the twisted Picard model itself is good at13.

At mark256/135 write a=22s,b=-135s^2. The even and odd coefficient
ratio is -1728s^3. The sixth-power criterion forces s to be a square or
-3 times a square, and the explicit rational 3-isogeny proves sufficiency.
The target-to-even ratio is -27(delta/(4s))^2, so delta/(4s) must be a
rational cube, again sufficient by scaling that isogeny. The odd map's
displayed rational functions satisfy the required identity exactly.
Maps of a given parity all have proportional differentials, so their
image in a product of two target curves is an elliptic subvariety; the
targets must be Q-isogenous. This proves necessity for the entire parity
line, rather than only for the displayed maps.

The resulting rank-two criterion is therefore supported. It applies to
the stated bielliptic Picard parameter models. It says neither that a
complete grid exists in that family nor that an isolated rational grid
must have such a parameterization. No official Lean checker is asserted.
