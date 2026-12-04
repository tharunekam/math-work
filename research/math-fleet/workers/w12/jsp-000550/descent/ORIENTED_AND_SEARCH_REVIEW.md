# Independent review of the next constructive steps

## Coefficient six: two norm substitutions, fourteen reciprocal factors

Let M=K(sqrt A) with [K:Q]=15. The starting norm equation is
N(w)=B; its coefficients are taken verbatim from the C14 class308
certificate. The complete root replay of ORIENTED_SHA256SUMS, SHA256
0669e6586d06609a2f2fafcfe63146b50be0562fc3cab89bc3f1108a59ec49e7,
returned zero with empty stderr and matched reciprocal_receipt.txt in
4.31475 seconds. All transitive source hashes were stable.

The encoded points z0,z1 satisfy N(z0)=B B' and N(z1)=B' T. This
changes the original task into constructing any element with norm T:
one divides z1 by it and divides z0 by the quotient. These divisions
are legitimate because the targets are nonzero. The absolute norm of
B' is 1,863,233,581,221,687. Its ideal consists of two distinct split
prime ideals of norms 3 and 621,077,860,407,229, both to exponent one.
The exact z1 removes the latter prime from the odd-valuation support
of T. Eleven places remain: two above 2, two above 3, and seven degree-one
places above 37,47,107,173,293,8431,17977. The two dyadic ramification
indices are 12 and 3. Complete target ideal factorization is checked.

More precisely T=s^2 times the product of fourteen supplied integral
field elements b_i. Exact multiplication checks both the square and
all the factors. The global Hilbert tests prove the reciprocal conics
u_i^2-b_i v_i^2=A are soluble at all places. Their relative quadratic
discriminant norms are checked independently from the coefficients;
they range from 576 to 37,748,736. Actual coordinates are not supplied.
Given them, v_i cannot vanish: A cannot be a square in K because its
absolute norm is -2. Hence (u_i+sqrt A)/v_i has norm b_i. Multiplying
the fourteen elements and scalar s gives norm T and therefore, by the
two divisions, a solution to the original class308 equation. This is
a verified reconstruction formula, not an assertion that fourteen
coordinate pairs are known. An auxiliary norm-unit witness is checked
separately and cannot on its own solve for B.

For the smallest reciprocal discriminant, the actual Brave/Magma run
verified the input norms 4761 and -2. It then timed out in 299.3 seconds,
version V2.30-1, seed2498597038, without coordinates. The exact input
and returned transcript hashes are retained. The class-group speedup
option was a discovery setting; no conditional class-group result or
timeout is used as a proof. The intended (c,h40) pairing is unresolved.

## Coefficient two: search model and three positive controls

The four-file SEARCH_CURVE_SHA256SUMS has SHA256
ba627a746808b2a4e84856a248e4f65155b82b44b71414d6bf312a79c6531e47.
The root also pinned the imported original curve, saturated point
coordinates and true-local control labels. The model's five integral
basis coefficient heights are 1,1,1,195,4303. Its change of variables
is the exact Weierstrass isomorphism. The replay checks the five known
generators lie on the changed curve, computes each group-law combination,
compares its abscissa to the recovered value, and checks the transformed
point on the original curve. The two relabelled half-generators use the
anchor adjustment before the matching-mask XOR is taken.

The three recovered abscissas are those of -H2, -H1+H2+H3, and -H1+H3.
The corresponding masks are 9003468,7094692,15016040. They furnish
positive end-to-end controls that the search can recover genuine points.
All three lie in the known subgroup, so the proven rank lower bound
remains five and no full rank upper bound follows. The actual root run
took 0.98303 seconds, returned zero with empty stderr, and matched the
frozen search_curve_replay.json exactly.
