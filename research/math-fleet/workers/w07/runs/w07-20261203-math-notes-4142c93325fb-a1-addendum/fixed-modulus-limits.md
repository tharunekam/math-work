# Fixed-modulus tests for q⁹p⁴r²

Let Ψ_j(x)=1+x+⋯+x^j. The polynomial residual of the hyperperfect
equation on three distinct prime bases is

    H(k,q,p,r) = k Ψ_9(q) Ψ_4(p) Ψ_2(r) −(k+1)q⁹p⁴r²−k+1.

**Proposition.** For every fixed positive integer L, the congruence
H≡0 modulo L has residue solutions with k odd, q≡1 modulo 12, and
q,p,r each relatively prime to L. Thus a contradiction based only on
vanishing of H modulo a fixed finite list of moduli, together with
these unit and parity conditions, cannot exclude this exponent pattern.

Write L=2^a B with B odd. Take k=B if B>1 and k=3 if B=1; this
is an odd positive multiple of B, at least three. Choose q≡1 and
p≡−1 modulo 12L. Modulo B put r≡1. Then q⁹p⁴r²≡1 and k≡0
modulo B, which gives H≡0 there.

At q=1,p=−1, direct expansion gives H=2f(r), where

    f(r)=((9k−1)/2)r²+5kr+(9k+1)/2.

This is an integer polynomial for odd k. At r=1, f(1)=14k is even,
and f'(r)=(9k−1)r+5k is odd for every integer r. Inductively, if an
odd s solves f(s)≡0 modulo 2^j for j≥1, exactly one of s and
s+2^j solves f≡0 modulo 2^(j+1). This follows by the binomial
expansion modulo 2^(j+1). Thus an odd r with f≡0 modulo 2^a
exists for every a≥1; for a=0 use any odd residue. Combine this
condition with r≡1 modulo B by the Chinese remainder theorem. The
result gives the required vanishing modulo L. All three base residues
are units. Representatives can also be chosen positive, distinct and
in any assigned strict order by adding multiples of 12L. No
primality, Euclidean remainder inequalities or exact equation is
asserted for these representatives.

Two useful fixed-modulus restrictions on actual solutions illustrate
the role of the assumptions.

* σ(n)≡2 modulo 8 and q≡1 modulo 4. Here Ψ_4(p)≡1 modulo 4,
  Ψ_2(r)≡r+2 modulo 4, and Ψ_9(q)/2≡(q+1)/2 modulo 4. Thus
  (r+2)(q+1)/2≡1 modulo 4. Since every odd residue modulo 4 is
  its own inverse, q≡2r+3 modulo 8.
* If 3∤k, then q≡1 modulo 3 gives n≡1 and σ(n)≡2 modulo 3.
  In this residue field Ψ_9(q)≡1, Ψ_2(r) is 0 at r=1 and
  1 at r=−1, and Ψ_4(p) is 2 at p=1 and 1 at p=−1. Therefore
  p≡1 and r≡−1 modulo 3.

These are residue sieves. Neither proves the required exclusion for
unbounded k,p,q,r, where constraints depending on the variables and
the quantitative remainder bounds remain available.
