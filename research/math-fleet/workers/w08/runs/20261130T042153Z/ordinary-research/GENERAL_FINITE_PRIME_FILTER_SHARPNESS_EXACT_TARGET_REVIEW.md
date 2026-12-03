# Independent review of general finite-prime filter sharpness

**Result: PASS, with no correction requested.** The complete ordinary proof
covers every fixed width L>=3, every prime p<L, and both the binary and odd
prime congruence constructions. The final residual-error definition retains
the necessary restriction that a failed prime lies below the width.

## Equality-payment family and growth

The threshold E=2*floor(log_p(L-1))+1 is sufficient. Its exponent e makes
every nonzero shift j smaller than p^e and gives at least ell carry digits
above position k in the remainder p^e-j. These pay the exact denominator
valuation v_p(j). The zero shift is exactly paid by construction. The whole
window has valuation e+v_p((L-1)!), strictly greater than its payment e
because p<L. All terms are positive.

The fixed-height padded-word correspondence is bijective. A word of cost d
and length t determines the exact exponent e=d-t; the unit condition prevents
collisions between different lengths. Removing the finitely many exponents
below E therefore gives the exact subtraction in formula (11). At odd primes
the removed terms are bounded by a polynomial times (h+1)^d, smaller than
lambda_p^d. At the binary prime the fixed-carry counts are binomial
coefficients, so the removed terms grow only polynomially. The family retains
the claimed exponential cube count, and its global definition permits the
arbitrary-height interpolation.

## Both progression constructions

For odd p, shifting every representative by one digit gives a zero units
digit. This ensures that both its own carry count and the block boundary
correction vanish, including at p=3. Its residue p*rho still covers every
class modulo a coprime modulus. The quotient remains a unit, reduction
modulo p^d recovers the original endpoint, and the stated fixed height
penalty is sufficient.

For p=2, an odd modulus M>=3 has a positive period T>=2. Each representative
selects exactly one bit from each of Delta=M-1 disjoint position pairs, so
all representatives have exactly Delta one-bits. Their residues Delta+u
cover every class modulo M. Appending that block raises the quotient's carry
count by Delta; scaling the endpoint by 2^Delta raises its exact valuation
by the same amount. The new quotient stays odd, and the threshold e>=E is
preserved. Exact division by the scale and reduction modulo 2^d recover the
original endpoint. The height is strictly below 2^(d+(T+1)*Delta).

For each branch, choosing d=floor(log_p(X+1))-B gives integer images at most
X and loses only a fixed positive factor in the counting lower bound. The
identity map covers modulus one. No aggregation across ambient heights or
equidistribution assertion is used. The numerical example 56 mapping to
1760 checks directly: 1760=2^5*55, the quotient has five one-bits, its residue
modulo three is two, and (1760/4) modulo 64 recovers 56.

## Selected-prime payment and the final exponent

For every selected prime r other than p, the explicit deep power exceeds
L. Its minus-one residue fixes the valuation of each shifted term to that
of j+1. The prescribed high digits in the low block supply enough carries
for each individual governor test. The endpoint's terminal digits then pay
the entire fixed window cost v_r(L!). These arguments include r=2 and primes
larger than the width.

The product of those forcing powers is coprime to p, so the progression
theorem supplies the lower count for the complete fixed-prime statement.
The unrestricted p-window failure bound supplies its matching upper bound.
For the residual union, the finite set of primes below L is nonempty because
L>=3. Choosing a prime attaining sigma_L supplies the lower bound without
assuming monotonicity in the prime. The explicit restriction p<L in the
residual definition makes the reviewed B_L upper bound applicable.

## Provenance and limits

The focused audit is bound to the frozen note and script, and its 46
progression maps, 24 deep-residue endpoints and two assembled finite-set
records match the source iteration domains. I inspected that audit and did
not rerun it or perform a new numerical scan. The universal review is based
on the mathematical arguments above, not on those finite cases.

All parameters remain fixed in the reviewed theorem. It supplies no uniform
claim for a growing prime set, no all-prime governor run and no R4 endpoint.
The family is divisible by the chosen failing prime, whereas actual R4
alignment requires that prime to divide n+1. No original priority, new Lean
verdict or catalog closure is asserted.

Reviewed note SHA256: `40cb61e550efe589cd5baa9a0cfb7f56e6e38cf85898dcd39a1cabef0d23608a`.
The exact-hash JSON report binds the previous ordinary results, the checked
BoundaryCarry source, the separate binary construction review and the
supplemental author audit. Earlier frozen artifacts remain unchanged.
