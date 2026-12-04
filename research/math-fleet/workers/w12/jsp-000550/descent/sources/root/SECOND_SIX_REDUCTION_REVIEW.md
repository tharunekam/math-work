# Independent review of the second coefficient-six conic and finite support

The class c=304 has an explicit quartic from checkpoint13. Pairing it
with h40 requires the sum class308. This packet reduces that remaining
cover to an exact norm equation and identifies the finite local work.
It does not give its solution coordinates or a pairing sign.

The cubic-algebra representative is the product of the three exact
Kummer representatives, divided by the invertible square (r-W)^2.
The root checked its signs and normalization. Its ternary coefficient
matrix C has norm(alpha)=-det(C)=n^2. With u=C00 and
v=C01^2-u*C11, exact Gram--Schmidt gives the claimed diagonal form.
A solution x^2-u*y^2=v yields diagonal coordinates
(1,x/(u*a),y/(u*e)), where a=v/u^2 and e=n/u^2; direct substitution
makes the quadratic form zero. The stored square scalings reduce this
to integral X^2-A*Y^2=B, with norms-2 and14177639161936963496220633.

PARI's global nfhilbert returns+1 for these exact inputs. Its documented
meaning is solubility of the homogeneous norm conic; since A has norm-2
it is not a square in K, and a nontrivial point has nonzero last
coordinate. Thus a solution of the affine norm equation exists.
Producing explicit coordinates remains a computational obligation.
The public Brave/Magma run verified its input norms and then timed out
at299.4s without coordinates; that attempt proves no further result.

The known h40 point gives a tangent quartic on its own elliptic twist.
The packet twists and square-normalizes it to the invariants of E43,
checks that the leading squareclass is the unramified character chi,
and checks both available Fisher Hessian identities. The third quartic,
compatible square root and final quadratic gamma are still missing.

The finite-support argument is conditional on that gamma being
constructed. The root reviewed it in detail. The first conic has
smooth reduction and an invertible Kummer representative outside
2,3,5,7,19,47,71,101,2141. For its isotropic vector v=(v1,v2,1), the
direction lattice is the image of O_K^3 under
d -> (d1-d3*v1,d2-d3*v2). At a place, select an index of minimal
valuation among the v_i. The other two axes form a local basis of
this lattice: the omitted axis is their integral linear combination.
The content ideal of gamma is therefore generated globally by the
nine quadratic coefficients from the three two-axis charts.

Projection from the primitive conic point gives a good integral
parameterization there. In the three etale cubic coordinates, the
branch condition makes the three nonzero values alpha_i*z_i^2 equal.
There are four distinct sign choices modulo simultaneous sign, giving
four distinct branch points. Thus the double cover has good reduction.
At residue sizes at least11, Hasse's bound supplies a local point away
from the two zero directions of the primitive quadratic gamma. For
an inert unramified character, its symbol is the parity of the
valuation of the content ideal. Split places contribute+1.

The character is already split over the original bad support and at
all real places. Among the added primes19,47,101, only four places
above47 are inert, with residue degrees1,1,3,3. The packet supplies
projective chart directions0,2,1,1 and verifies nonzero local squares.
Once gamma is known, these places give four explicit corrections to
the content-ideal character. The ideal character may be computed from
an exactly verified small ideal representative and principal factor;
no unverified class-group order is required for such a certificate.

The frozen SECOND_REDUCTION_SHA256SUMS digest is
960e07e0c7e052eb8d0e5e99e90e77472c7bd57592a496037fe99f2ce21ae6d0.
The root replayed the complete first-conic reconstruction followed by
this reduction and finite-support computation in42.27773s, with zero
exit, empty stderr, stable transitive dependency hashes and exact
agreement with second_reduction_receipt.txt. The proof is mathematical
and exact CAS arithmetic, not an end-to-end Lean formalization.

## Same-first-quartic known-zero control

The root also reviewed and replayed PAIRING_CONTROL_SHA256SUMS, digest
500bd357a2ce9105bd2d50c76f373e7e41e2738e33cee37a1c57def3eb80b98f.
The second argument is the Kummer class of 2H40 and therefore zero.
Its normalized twisted tangent quartic has leading squareclass chi.
The compatible triple uses g304 twice. The relative-cubic square root
is reconstructed over the base field and verified by exact squaring;
the formula follows from the characteristic polynomial of that root.
The resulting quadratic gamma has degree two. Its projected-plane
coefficient ideal is proved principal by exact HNF equality. All four
exceptional local valuations and content corrections vanish, giving
the required global sign+1. A separate exact HNF equality with the
inert prime over23 checks the nonprincipal representative branch on
the second prime above47 and reproduces its Artin sign-1.

The provisional class-group machinery is used only to discover explicit
generators; the HNF equalities are the certificates. The root run took
30.53358s, returned zero with empty stderr, and matched the entire frozen
pairing_control_receipt.txt exactly. This control validates the method
on a known zero pairing. It does not compute the intended h40 pairing.
