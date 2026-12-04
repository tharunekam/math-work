# Normalized slope four never contributes in dimension at least twelve

**Ordinary theorem.** Let q=2^m, m≥6. If d≡−1 mod(q−1) and
d≡−4 mod(q+1), then δ_(2m)(x^d)≥6. Conjugation, inversion and output
Frobenius transfer this exclusion to the equivalent representatives.
This is the second specifically completed pure-power circle family (after
slope two). No universal A401119 theorem or Lean receipt is claimed.

For m≥124 the general two-pole/trace-character argument, manuscript
bb5212a71c29983b2e3a6116b6f6a74f0556b9d1, applies with k=2. Here
r=4, and the fixed-norm trace map has degree 41. No empirical estimate
is used at large m.

For the hard finite degrees m<128 with m odd or m≡2 mod4, the attached
independent verifier checks every one of the 92 degrees 6≤m<128 of
these types, using 48 divisibility-minimal or otherwise retained tested
field rows and the odd-index transfer below. A 49th row at m=166 is a
separate geometric control. The table includes 312 actual inputs across
49 fields; for each field the normalized exponent d itself and its six
or more disjoint increment-one inputs are given in the independent
receipt. Every listed derivative is evaluated by repeated squaring in
an independently checked field tower, not inferred from the projected
collision alone.

The odd-index transfer is valid as follows. If m=h·e with e odd and
Q=2^h, then Q−1|q−1 and Q+1|q+1. Thus on F_(Q²) the restriction
of d satisfies exactly the two congruences for normalized slope four at
h; these determine the power modulo Q²−1. Both maps vanish at zero.
The proof needs no such restriction at an even index.

For 4|m and m≥12 take a primitive fifth root ζ in F_q. The trace-one
circle coordinate h with Tr(1/h)=1 gives derivative h⁵ for this slope;
h and ζ h give two distinct pairs at the same output whenever both
reciprocal traces are one. On the affine codimension-two set
Tr(t)=Tr(t/ζ)=1 the form Q(t)=Tr(t⁵) is nonconstant: its polar form
is Tr((s⁴+s^(q/4))u), and its radical has dimension four, because
s⁴=s^(q/4) is equivalent after fourth powers to s¹⁶=s. A totally
isotropic subspace therefore has dimension at most (m+4)/2<m−2.
As in the slope-two argument, at least q/16 points of this affine set
have Q=0. Each yields two circle pairs (h=1/t and ζh) and a base
pair at h⁵ via the soluble AS equation x²+x=t⁵. There are at least
q/80 distinct such outputs. At the only remaining multiple of four,
m=8, the pre-existing GF(2¹⁶) table b382d718eed5fb5a99fd40592d423934a7b05056
gives d=33149, output 10533, pairs starting at 782,834,1492 in the
binary field basis with modulus 65581. All six powers are replayed.

## Reproducibility and independent field validation

| Artifact | Immutable Git blob in tharunekam/math-work |
|---|---|
| Fixed two-polynomial C++ rectangle witness extractor (no enumeration of the ambient field) | df2f72ff8cdc3cdf8d3a47c4edb8ef8778f35d8c |
| 49 witness rows, including the two prime-degree and doubled-prime-degree controls | ced691f68db993885a1fd407a65ca046877ea6ae |
| Independent pure-Python field, AS lifting, and normalized full-power verification | 47e38434a70d8f7f1b70ed5313ae8f5c94ca7aa2 |
| Full replay with each normalized d, all inputs, outputs, and the 92-degree coverage map | 268bcd7f20f39d0ea94e31beb426c5292be6ea89 |

Run python3 quartic-rectangle-verify.py quartic-rectangle-effective.tsv.
The script checks each input basis polynomial by the Rabin criterion,
verifies that all quadratic towers have trace-one constant, solves AS
equations by binary row reduction, constructs the actual quadratic
extension inputs, transfers from the radial representative to the
specified normalized slope-four power by undoing the output Frobenius
and inverting the permutation, and directly evaluates both full powers
for every input. There is no positive inference from failed search.

The bounded C++ discovery used a polynomial resultant in v=t+z, after
fixing output norm B and squared trace R. Up to a factor v¹² this is

    Res_t( (t⁴+t+v)v⁴+B, t(t+v)²(t²+t+1)²v³+R ).

The factor removed consists of the extraneous v=0 branch. The reduced
resultant has degree 41. At m=83 and m=166 both specialized polynomials
are squarefree; there are three rational v roots producing three cells.
The independent verifier reconstructs the specialized resultant at 42
distinct scalars from the determinant of multiplication in the quartic
companion algebra and checks degree and derivative gcd. These prime
certificates are independent witnesses for the asymptotic descent, but
the general group-theoretic proof does not require them. For the single
m=46 row the first 192 sampled cells yielded no certified triple; the
next, previously unexamined block gave the witness at deterministic
trial 195. The final table contains every required finite field.
