# Simultaneous rank obstructions on eleven quadratic-twist families

Fix the eleven reduced positive branch shapes (p,q) in the five-input catalog. Let E be Y²=Z(Z−p)(Z−q), separately for each shape. Let B be the product of the 33 odd primes dividing at least one of the eleven values pq(q−p). Consider positive squarefree d≡1 mod 8 with gcd(d,B)=1, ordered by d.

The eleven global root-number signs of the quadratic twists Eᵈ are **jointly uniform** on all 2048 vectors. For density one of these d, the eleven 2-primary Selmer coranks are simultaneously 0 or 1, with value 0 in precisely the positive-sign coordinates. In particular, on a subfamily of relative density **1/2048**, every one of the eleven rational isogeny classes has no marked primitive triple at all. A triple with two distinct marked abscissas 0 and x>0 needs a rational nontorsion point on its curve in these families.

One explicit arithmetic progression giving the all-positive sign vector consists of squarefree d≡124489 mod 149904555865349917954747230184762902263382373757550437073944413574672492760. For density one inside this progression, all eleven rational isogeny classes are unmarked. This density statement allows exceptions inside the progression. The finite exact two-descent bounds for the representative d=124489 are 4, 4, 2, 4, 2, 4, 8, 4, 4, 4, 4. They verify the even parities, while determining the actual ranks for that representative would require further work.

## Independent signs

At any odd prime ℓ dividing pq(q−p), the primitive gaps give a unit c₄=16(p²−pq+q²) and multiplicative reduction. The conductor exponent there is one. Other odd primes have good reduction. For d in the indicated family its fundamental discriminant equals d and its quadratic character has χᵈ(2)=χᵈ(−1)=1. The coprime twist root-number formula of Rohrlich gives w(Eᵈ)=w(E) times the product of (d/ℓ) over the odd prime divisors of pq(q−p). [Rohrlich, Galois theory, elliptic curves, and root numbers, p. 338](https://www.numdam.org/item/CM_1996__100_3_311_0/)

The 11 by 33 incidence matrix of these prime sets has rank eleven over the field of two elements. A set of independent columns is 3, 5, 7, 11, 13, 17, 19, 23, 29, 47, 53. Every 33-bit Legendre-symbol vector has the same relative frequency, since the Chinese remainder theorem gives the same number of reduced residue classes for each vector. Squarefree positive integers are equidistributed among reduced classes modulo 8B, by the usual squarefree sieve or Möbius inversion. Each root-number sign vector thus occurs with frequency 2⁻¹¹. The numerical example uses full two-descent on each primitive model. Parity of its two-Selmer rank agrees with its 2-primary Selmer corank by the alternating Cassels pairing on the finite quotient, and the latter has parity determined by the global root number. The explicit twist at d=124489 also receives a separate full local two-descent parity check. [Two-parity theorem](https://arxiv.org/abs/math/0610290)

Smith's theorem gives density zero to twists of 2-primary Selmer corank at least two over the signed integers. Intersecting this exceptional set with our fixed positive-density family or any one fixed reduced residue class preserves relative density zero. A union of eleven such exceptional sets still has density zero. The unconditional Mordell–Weil rank inequality then makes every positive-sign coordinate have rank zero outside that union. The signs alone leave open the Mordell–Weil rank of a negative-sign coordinate. [Smith, Theorem 1.1 and equations (1.1)–(1.2)](https://arxiv.org/html/2503.17619v1)

## Why rank zero excludes all charts in the class

For each of the eleven primitive shapes, the verifier exhibits, at every possible odd prime isogeny degree, a nonsquare Frobenius discriminant obstructing an invariant line. Quadratic twisting multiplies the representation at that prime degree by scalar characters, hence preserves the absence of invariant lines. All three rational two-isogenies lead to neighbors having only their dual rational two-isogeny. Indeed neither pq nor q(q−p) is square, and p(p−q) is negative. Scaling the roots by d leaves these square classes unchanged. This proves that the original twist is the sole curve with full rational two-torsion in its rational isogeny class.

There is no rational point of odd prime order. A rational point of order four would give, after quotienting by its double, a rational order-two subgroup distinct from the dual kernel in a neighbor. The twist consequently has torsion exactly (ℤ/2)². A rank-zero twist has no point away from the branch points and infinity, whereas an integral chart has a rational origin above all three finite branch points. No other curve in its class has the full rational two-torsion required for a chart.

For a complementary height estimate valid uniformly in these twists, let K₀ bound the duplication gcd on doubles for the primitive gaps. One may take 2^(2m+2) for the unique even gap of depth m and multiply by ℓ^(2e) over odd prime divisors of gap depth e≥2. On the roots dp,dq every prime dividing squarefree d has zero loss on all doubles, while the other loss bounds are unchanged. For every nontorsion P on the positive twist,
    
    exp(24 ĥ(P)) ≥ d³ q(q−p)²/K₀.

This follows by applying the real duplication bound to the numerator of Z(2P), which exceeds dq, and telescoping. [Shared-prime argument](../split-global-height/GlobalBound.md)

Run `node verify-twist-signs.mjs` to reproduce the eleven local descent parities, all odd-isogeny witnesses, the incidence-matrix rank and the specific residue class.
