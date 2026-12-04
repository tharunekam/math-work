# Independent review of constructed Selmer spaces and exact quartic covers

The following checks concern the still incomplete coefficient-two and
coefficient-six length-five reductions. A rational point on an auxiliary
conic constructs a genus-one quartic; it is not a rational point on that
quartic and does not by itself settle an original interval pair.

## Coefficient two: two verified quartics

The root reconstructed the original matching representatives for masks
10649644 and 2277420, rather than trusting search-normalized equations.
For the marked cubic algebra M=K[s], the original representative is
alpha=u/Norm(u). The matrix A extracts the part of alpha*h^2 that must
vanish to make that expression linear in the elliptic two-division root.
The matrix B is its negative linear coefficient. The supplied nonzero
vector h satisfies h^t A h=0 by exact field arithmetic.

The line-pencil parametrization H=Q(l)h-2B_Q(h,l)l lies identically on
the conic. The quartic g=H^t B H has degree four and nonzero discriminant.
The checker verifies the full polynomial identity for its map to the
original elliptic curve, with the relative cubic norm computed as a
multiplication determinant. The original matching mask is retained in
this map. It further proves that the Jacobian normalization uses an
actual square in K, not just equal j-invariants. The two normalized
quartics have the same exact I and J.

The root replayed both packets with PARI/GP 2.17.2. Class10649644 took
15.23213s; class2277420 took 7.80970s. Both runs returned zero, had empty
stderr, retained stable frozen input hashes, and reproduced their JSON
coefficients and invariants exactly. See the corresponding receipts in
checkpoint13-replay/. No class group assumption or GRH hypothesis is
needed to verify these explicitly supplied witnesses. The five known
classes span only the already certified subgroup; there is no new
upper rank assertion here.

The frozen manifests are
general/ratio2/matching-pairing/verified/CLASS10649644_SHA256SUMS,
digest ea52808fea438d818a8a409a8009a34bf91c2c650d82abdd41c6c75720f258cd,
and CLASS2277420_SHA256SUMS,
digest 7958b31f30ae9bb8c393f091c43c5408e742ab9f4f6d2f7063fb47a6c7287c5f.

## Coefficient six: the larger constructed Selmer space

Nine presentations b,h0,h40,h43,h5,h6,h57,h58a,h58b generate a subspace
U of dimension eight. Eight independent finite characters give a lower
bound, and exact square extraction in the degree-45 absolute field
proves the unique remaining binary relation, mask240. The new common
class c has mask304, equivalently448.

The exact intersections are

    U intersect Sel2(E0)=U intersect Sel2(E3)=<b,h0,c>,
    U intersect Sel2(E40)=U intersect Sel2(E43)=<b,h40,h43,c>.

These dimensions, three and four, are lower bounds for the entire
global Selmer groups, not upper bounds. The root checked the comparison
of the quadratic twists outside the remaining odd places and the
native local Kummer conditions at all 22 places above 3,7,71. For E0
the recorded image spans are complete at all 22 places. For E43 they
are complete at 21 places; the last place has a certified subgroup.
The lower intersection imposing that subgroup equals the upper
intersection ignoring that last condition, so no completeness is
assumed at that place. Dividing the presentation counts by the
order-two kernel gives precisely the stated dimensions.

The five additional geometric quaternion evaluations on the original
class3 quartic vanish on all surviving rational cylinders. They supply
no exclusion. The root replayed the full GP computation and separate
Python intersection, in 68.20861s total, with empty stderr and exact
agreement with both frozen outputs. The manifest digest is
30ff406f83612bd8a4491c5b5bd022263becbf3c753d34b89f6ea074e869f68e.

## Coefficient six: a verified cover for c

The new witness satisfies X^2-DY^2=N exactly over the degree-15 field,
with Norm(D)=1 and Norm(N)=-21306969. The packet reverses the stored
square scalings and all conic basis changes, verifies the original
Kummer conic, and parametrizes it. The resulting nonsingular quartic
has the correct invariants up to an explicitly checked square scaling.

The root added an independent check after the worker's frozen code.
Writing alpha*Z^2=Craw+Braw*r and graw=-Braw/sc, the relative norm is
computed as a 3 by 3 multiplication determinant. The full identity

    (P_y Q_y Norm(Z))^2
      = Craw^3 - c4(E43)*Craw*graw^2/48 - c6(E43)*graw^3/864

was verified as a polynomial identity. The check also verifies the
norm of alpha, the elliptic invariant scaling, degree four and nonzero
discriminant. It supplies a direct certificate for the covering map,
in addition to the Jacobian-invariant check. This run took 29.86588s,
with empty stderr and the exact worker transcript followed by the
root's completion marker. See class304_cover_audit.gp and
checkpoint13-replay/six-class304.receipt.json.

FIRST_SHA256SUMS digest is
8a426544ca94a6dca019d19bcbfffb6aee9565fc82d6e6d2878b10103ad0bf45.
The provisional class-group work used to discover a witness is not a
premise: the independent replay uses only the displayed field elements.

For the next step the root checked Fisher, *On binary quartics and the
Cassels--Tate pairing*, Theorem3.1 and Remarks3.2--3.3,
https://arxiv.org/pdf/2208.14977, also published as
https://doi.org/10.1007/s40993-022-00376-z. The formula requires three
compatible quartics, exact cubic invariants and verified local symbols.
Equal squareclasses alone cannot replace the exact representatives in
the formula for the quadratic gamma. No pairing value follows from the
witnesses recorded here.

## Local root numbers, with their precise scope

The coefficient-six signs are E0,E3:+1 and E40,E43:-1. The root reviewed
the local formulae, the dyadic isogeny construction and the formal
Haar-volume argument in c/ratio6/root-number/ROOT_NUMBERS.md. At the
hard dyadic place, the Hensel data v(f)=542 and v(f')=20 give root
precision at least522. The two cubic discriminant valuations124,236
and ramification index12 give a sufficient stability threshold497.
Both additive models have Tamagawa number1; the normalized differential
gives volume exponent9, and both auxiliary Hilbert symbols are+1.
Thus that local sign is-1. The other finite and real signs are included
explicitly in the transcript.

The root checked the p=2 isogeny root-number formula against
Dokchitser--Dokchitser, Theorem5.7, https://arxiv.org/pdf/0906.1815,
and the tame cases against Conrad--Conrad--Helfgott, Theorem3.1,
https://math.stanford.edu/~conrad/papers/rootnumberfinal.pdf.
The root also added exact primality checks for every rational prime
used in the Hilbert-symbol ideal factorizations, including the 65-bit
prime, and checked that the factored ideals multiply to the inputs.

The actual combined replay took40.71680s, with empty stderr, the exact
frozen output and the extra prime-support audit marker. Manifest digest:
5a64a2d45033d2d7dbe32462d090437fad9b325f0aad929f8aa2a8aa12622b23.
These are epsilon-factor signs. No algebraic rank parity or rank upper
bound is inferred. The separate public Magma root-number attempt timed
out and supplies no independent sign.
