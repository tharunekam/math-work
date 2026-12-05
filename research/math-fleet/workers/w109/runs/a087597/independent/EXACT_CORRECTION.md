# Exact correction to the one-digit construction

The one-digit construction has target Q(X) = T(6X) = 18X²+3X at X=10^r. The exact correction to this target can have at most finitely many triangular preimages, as a direct application of W53's paper theorem. There is also an independent elementary constraint on every individual solution.

## Scope of the existing finiteness theorem

The five digit-run patterns in ONE_DIGIT.md are the explicit inverse branches for this sparse target. If the terminal digit is E, direct evaluation of the decimal word gives

    9(8m+1) = 800 A · 10^p X²
               + 8(−100A+90B+10C)X² + 80(E−C)X + (9−8E).

In W53's notation the free leading term is 8A·10^L with L=p+2r+2. The boxed inverse branch polynomial therefore has B(0)=9−8E. All five possible terminal digits are at least 3, making B(0)<0.

For this degree-two Q, W53's inverse-rigidity theorem states that infinitely many exact solutions force a polynomial square P(X)² = B(X)+8A·10^b X^(2h) with h=1 or h=2, along an infinite subsequence. It permits different and arbitrarily long input prefixes initially. At X=0 the required identity would imply P(0)² = 9−8E < 0. Thus W53 rules out an infinite family for this corrected sparse target even when the input prefix is allowed to change freely. The cited proof uses the p-adic Subspace Theorem. The argument does not compute every finite exceptional solution.

[W53, Decimal inverse rigidity, sections 1–5](https://github.com/tharunekam/math-work/blob/e707a3b88ac51052a0e0d687261167b80a5f4feb/research/math-fleet/workers/w53/runs/20261204T2236Z-a087597/inversion/DECIMAL_INVERSE_RIGIDITY.md)

## Congruences for each individual candidate

The terminal-digit tests eliminate three patterns. For the remaining two, (A,B,C,E)=(1,0,8,5) or (2,1,9,6), the discriminant simplifies to

    F = (800 A · 10^p − 160) · 10^(2r) − 240 · 10^r + 9 − 8E.

A triangular preimage requires F = (3(2n+1))². If 10^s≡1 modulo q, the residue of F modulo q depends only on p and r modulo s. Enumerating the 3,600 pairs with s=60 against the listed square-residue tables eliminates the second digit type completely. For the first type the only residue pair (p,r) is (1,0). Repeating at s=504 and respecting compatibility modulo gcd(504,60) leaves only (1,0) modulo 504. Consequently **every** exact preimage of the corrected target has leading run length p≡1 (mod 2520) and exponent r≡0 (mod 2520). In particular there are no exact preimages for any 1≤r<2520, even if the input length itself is unbounded.

The degenerate exponent pair (p,r)=(1,0) makes the arithmetic expression a square for the first type, although r=0 lies outside the stated digit patterns. This explains the surviving residue pair in these periodic tests. The stronger finiteness conclusion uses the separate theorem above.

Run `python exact_correction.py` to verify the modular result. The checker constructs square-residue tables by direct squaring, checks each claimed period and uses only integer arithmetic.
